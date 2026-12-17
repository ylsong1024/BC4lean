import BC4lean.SL3ZGroupedAuxRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-! # The verified bound for the grouped deformed reduced kernel -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical unitInterval

variable {G L M : Type*} [Group G] [MulAction G L] [Fintype M] [DecidableEq M]

local notation "H" E => PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E}))

/-- The input value at a transported label, with zero outside E. -/
noncomputable def endpointValue (E : Finset L) (w : M → Option {D // D ∈ E} → ℂ)
    (j : M) (d : L) : ℂ :=
  if h : d ∈ E then w j (some ⟨d,h⟩) else 0

/-- Pointwise value of the assembled operator for one word. -/
noncomputable def canonicalWordRow (B E : Finset L) (gs : List G) (special : {D // D ∈ E})
    (t : I) (a : M → ℂ) (w : M → Option {D // D ∈ E} → ℂ)
    (d : Option {D // D ∈ E}) : ℂ :=
  let A : ℂ := trajectoryOldAmplitude t
  let C : ℂ := trajectoryNewAmplitude t
  let R := gridFrequent gs B
  (match d with
   | none =>
      (A * A) * ((R.card : ℂ) * ∑ j : M, a j * w j none) +
        (A * C) * (∑ z ∈ R, ∑ j : M, a j * endpointValue E w j (gs.prod⁻¹ • z))
   | some d =>
      (A * C) * (∑ j : M, a j * ((if d.val ∈ R then 1 else 0) * w j none)) +
        (C * C) * (∑ j : M, a j * (if d.val ∈ R then 1 else 0) *
          endpointValue E w j (gs.prod⁻¹ • d.val))) +
    (trajectoryCorrection t : ℂ) *
      (correctionCoordinate none (some special) t d *
        ((1 - (R.card : ℂ)) * ∑ j : M, a j * (A * w j none + C * w j (some special))))

theorem canonicalBlockAssembly_apply (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (special : {D // D ∈ E})
    (t : I) (ξ : H E) (i : M) (x : G) (d : Option {D // D ∈ E}) :
    canonicalBlockAssembly B E as special t ξ i (x,d) =
      ∑ gs ∈ matrixKernelWords as,
        canonicalWordRow B E gs special t (fun j => matrixKernelWordCoeff as gs i j)
          (fun j z => ξ j (gs.prod⁻¹ * x,z)) d := by
  unfold canonicalBlockAssembly
  simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, canonicalCorrectionBlock_apply]
  cases d with
  | none =>
    simp only [canonicalTwoLabelBlock_apply_none, canonicalInitialLabelBlock_apply_none,
      canonicalFinalLabelBlock_apply_none, canonicalScalarBlock_apply_none, mul_zero, zero_add,
      Finset.mul_sum, ← Finset.sum_add_distrib, canonicalWordRow, endpointValue]
    apply Finset.sum_congr rfl
    intro gs _
    ring
  | some d =>
    simp only [canonicalTwoLabelBlock_apply_some, canonicalInitialLabelBlock_apply_some,
      canonicalFinalLabelBlock_apply_some, canonicalScalarBlock_apply_some, mul_zero, add_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib, canonicalWordRow, endpointValue]
    apply Finset.sum_congr rfl
    intro gs _
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [DecidableEq M] in
/-- The exact auxiliary row for canonical left and right endpoint
coding is the word contribution of the assembled block operator. -/
theorem auxiliaryRowEval_canonicalWordRow (B E : Finset L) (gs : List G)
    (special : {D // D ∈ E}) (t : I) (a : M → ℂ) (w : M → Option {D // D ∈ E} → ℂ)
    (d : Option {D // D ∈ E})
    (hl : ∀ z ∈ gridFrequent gs B, z ∈ E) (hr : ∀ z ∈ gridFrequent gs B, gs.prod⁻¹ • z ∈ E) :
    auxiliaryRowEval a w d
      (gridAuxMatrix gs B (encodeEndpoint E) (fun z => encodeEndpoint E (gs.prod⁻¹ • z))
        none (some special) t) =
      canonicalWordRow B E gs special t a w d := by
  unfold gridAuxMatrix
  rw [auxiliaryRowEval_trajectoryAuxMatrix]
  let R := gridFrequent gs B
  have hR : R ⊆ E := hl
  have hw (z : L) (hz : z ∈ R) (j : M) :
      w j (encodeEndpoint E (gs.prod⁻¹ • z)) = endpointValue E w j (gs.prod⁻¹ • z) := by
    rw [encodeEndpoint_mem _ _ (hr z hz), endpointValue, dif_pos (hr z hz)]
  cases d with
  | none =>
    have hzero (u : L → Option {D // D ∈ E}) :
        (∑ z ∈ R, if none = encodeEndpoint E z then ∑ k : M, a k * w k (u z) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      exact if_neg (none_ne_encodeEndpoint_of_mem E z (hl z hz))
    have hright :
        (∑ z ∈ R, ∑ k : M, a k * w k (encodeEndpoint E (gs.prod⁻¹ • z))) =
          ∑ z ∈ R, ∑ k : M, a k * endpointValue E w k (gs.prod⁻¹ • z) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [hw z hz]
    dsimp only [R] at hzero hright
    simp only [if_true, canonicalWordRow]
    rw [hzero (fun _ => none), hzero (fun z => encodeEndpoint E (gs.prod⁻¹ • z)), hright]
    ring
  | some d =>
    have hleft (u : L → Option {D // D ∈ E}) :
        (∑ z ∈ R, if some d = encodeEndpoint E z then ∑ k : M, a k * w k (u z) else 0) =
          if d.val ∈ R then ∑ k : M, a k * w k (u d.val) else 0 :=
      sum_encodeEndpoint_row R E d _ hR
    dsimp only [R] at hleft hw
    simp only [Option.some_ne_none, if_false, canonicalWordRow,
      Finset.sum_const_zero, mul_zero, zero_add, add_zero]
    rw [hleft (fun _ => none), hleft (fun z => encodeEndpoint E (gs.prod⁻¹ • z))]
    by_cases hD : d.val ∈ gridFrequent gs B
    · simp only [hD, if_true, mul_one, one_mul, hw _ hD]
      ring
    · simp only [hD, if_false, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
      ring

/-- Canonical grouped kernel with a common label coordinate and a
distinguished old coordinate. -/
noncomputable def canonicalGroupedKernel (B : Finset L) (special : L)
    (as : List (Matrix M M (GroupAlgebra G))) (t : I) :
    let E := groupedEndpointSet B special as
    Matrix (M × Option {D // D ∈ E}) (M × Option {D // D ∈ E}) (GroupAlgebra G) :=
  let E := groupedEndpointSet B special as
  groupedDeformationKernel B as (fun _ => encodeEndpoint E)
    (fun gs z => encodeEndpoint E (gs.prod⁻¹ • z)) none
      (some ⟨special, Finset.mem_insert_self _ _⟩) t

theorem groupedDeformationOperator_eq_canonicalBlockAssembly_of_subset (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (special : {D // D ∈ E}) (t : I)
    (hl : ∀ gs ∈ matrixKernelWords as, ∀ D ∈ gridFrequent gs B, D ∈ E)
    (hr : ∀ gs ∈ matrixKernelWords as, ∀ D ∈ gridFrequent gs B, gs.prod⁻¹ • D ∈ E) :
    groupedDeformationOperator B as (fun _ => encodeEndpoint E)
      (fun gs z => encodeEndpoint E (gs.prod⁻¹ • z)) none (some special) t =
      canonicalBlockAssembly B E as special t := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  apply lp.ext
  funext p
  obtain ⟨x,d⟩ := p
  rw [groupedDeformationOperator_apply, canonicalBlockAssembly_apply]
  apply Finset.sum_congr rfl
  intro gs hgs
  exact auxiliaryRowEval_canonicalWordRow (M := M) B _ gs _ t (fun j => matrixKernelWordCoeff as gs i j)
    (fun j z => ξ j (gs.prod⁻¹ * x,z)) d
    (hl gs hgs)
    (hr gs hgs)

theorem groupedDeformationOperator_eq_canonicalBlockAssembly (B : Finset L) (special : L)
    (as : List (Matrix M M (GroupAlgebra G))) (t : I) :
    let E := groupedEndpointSet B special as
    let special' : {D // D ∈ E} := ⟨special, Finset.mem_insert_self _ _⟩
    groupedDeformationOperator B as (fun _ => encodeEndpoint E)
      (fun gs z => encodeEndpoint E (gs.prod⁻¹ • z)) none (some special') t =
      canonicalBlockAssembly B E as special' t := by
  dsimp only
  exact groupedDeformationOperator_eq_canonicalBlockAssembly_of_subset _ _ _ _ _
    (fun _ hgs _ hz => mem_groupedEndpointSet_left B special as hgs hz)
    (fun _ hgs _ hz => mem_groupedEndpointSet_right B special as hgs hz)

theorem reducedMatrixNorm_groupedKernel_le_of_subset [Nonempty L] (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (special : {D // D ∈ E}) (t : I)
    (hl : ∀ gs ∈ matrixKernelWords as, ∀ D ∈ gridFrequent gs B, D ∈ E)
    (hr : ∀ gs ∈ matrixKernelWords as, ∀ D ∈ gridFrequent gs B, gs.prod⁻¹ • D ∈ E) :
    reducedMatrixNorm (groupedDeformationKernel B as (fun _ => encodeEndpoint E)
      (fun gs z => encodeEndpoint E (gs.prod⁻¹ • z)) none (some special) t) ≤
      100 * ((as.length : ℝ) + 2) ^ 3 * (1 + (B.card : ℝ)) *
        (as.map reducedMatrixNorm).prod := by
  rw [← norm_groupedDeformationOperator_eq,
    groupedDeformationOperator_eq_canonicalBlockAssembly_of_subset _ _ _ _ _ hl hr]
  exact norm_canonicalBlockAssembly_le _ _ _ _ _

/-- Lemma 5.2's exact cubic constant for the actual reduced kernel of
an already grouped word. No assumption about an operator identification
or a coefficientwise absolute-value bound enters this theorem. -/
theorem reducedMatrixNorm_canonicalGroupedKernel_le [Nonempty L]
    (B : Finset L) (special : L) (as : List (Matrix M M (GroupAlgebra G))) (t : I) :
    reducedMatrixNorm (canonicalGroupedKernel B special as t) ≤
      100 * ((as.length : ℝ) + 2) ^ 3 * (1 + (B.card : ℝ)) *
        (as.map reducedMatrixNorm).prod := by
  unfold canonicalGroupedKernel
  rw [← norm_groupedDeformationOperator_eq, groupedDeformationOperator_eq_canonicalBlockAssembly]
  exact norm_canonicalBlockAssembly_le _ _ _ _ _

end BC4lean.SL3Z
