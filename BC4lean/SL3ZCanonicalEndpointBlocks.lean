import BC4lean.SL3ZGroupedDeformationOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-! # The three retained-label blocks with common endpoint coding -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L M : Type*} [Group G] [MulAction G L] [Fintype M] [DecidableEq M]

/-- The old scalar coordinate in the finite auxiliary space. -/
def oldEndpointEmbedding (G E : Type*) : G ↪ (G × Option E) where
  toFun g := (g, none)
  inj' := fun _ _ h => congrArg Prod.fst h

/-- Inclusion of the same finite subset into the original label space
and into the new optional labels. -/
def endpointSubtypeEmbedding (E : Finset L) : {D // D ∈ E} ↪ L :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Both end labels are retained and relabeled consistently. -/
noncomputable def canonicalTwoLabelBlock (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) →L[ℂ]
      PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) :=
  (matrixRelabelEndpoints (endpointSubtypeEmbedding E) Function.Embedding.some).comp
    ((matrixMaskKernelChain B
      (fun v : ZMod (as.length + 2) => frequentVisitWeight as.length v.val) as).comp
        (matrixRelabelEndpoints Function.Embedding.some (endpointSubtypeEmbedding E)))

/-- Initial label retained, scalar coordinate at the input. -/
noncomputable def canonicalInitialLabelBlock (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) →L[ℂ]
      PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) :=
  (matrixRelabelEndpoints (endpointSubtypeEmbedding E) Function.Embedding.some).comp
    ((∑ k ∈ Finset.range (as.length + 1),
      initialLabelCutOperator B (frequentVisitWeight as.length) (as.take k) (as.drop k)).comp
        (matrixEndpointRestrict (oldEndpointEmbedding G {D // D ∈ E})))

/-- Final label retained, scalar coordinate at the output. -/
noncomputable def canonicalFinalLabelBlock (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) →L[ℂ]
      PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) :=
  (matrixEndpointExtend (oldEndpointEmbedding G {D // D ∈ E})).comp
    ((∑ k ∈ Finset.range (as.length + 1),
      finalLabelCutOperator B (frequentVisitWeight as.length) (as.take k) (as.drop k)).comp
        (matrixRelabelEndpoints Function.Embedding.some (endpointSubtypeEmbedding E)))

private theorem norm_contractive_sandwich {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
    (S : C →L[ℂ] D) (T : B →L[ℂ] C) (R : A →L[ℂ] B)
    (hS : ‖S‖ ≤ 1) (hR : ‖R‖ ≤ 1) : ‖S.comp (T.comp R)‖ ≤ ‖T‖ := by
  have h := (ContinuousLinearMap.opNorm_comp_le T R).trans
    (mul_le_of_le_one_right (norm_nonneg _) hR)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hS h (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_canonicalTwoLabelBlock_le [Nonempty L] (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    ‖canonicalTwoLabelBlock B E as‖ ≤ ((as.length : ℝ) + 2) * (as.map reducedMatrixNorm).prod := by
  unfold canonicalTwoLabelBlock
  refine (norm_contractive_sandwich _ _ _ ?_ ?_).trans ?_
  · exact norm_matrixRelabelEndpoints_le _ _
  · exact norm_matrixRelabelEndpoints_le _ _
  · simpa only [Nat.cast_add, Nat.cast_ofNat, mul_one] using
    (norm_matrixMaskKernelChain_le B
      (fun v : ZMod (as.length + 2) => frequentVisitWeight as.length v.val)
      1 (fun v => norm_frequentVisitWeight_le _ v.val) as)

theorem norm_canonicalInitialLabelBlock_le [Nonempty L] (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    ‖canonicalInitialLabelBlock B E as‖ ≤
      ((as.length : ℝ) + 1) * (Real.sqrt (B.card : ℝ) * (((as.length : ℝ) + 2) * 2) *
        (as.map reducedMatrixNorm).prod) := by
  unfold canonicalInitialLabelBlock
  refine (norm_contractive_sandwich _ _ _ ?_ ?_).trans ?_
  · exact norm_matrixRelabelEndpoints_le _ _
  · exact norm_matrixEndpointRestrict_le _
  · simpa only [mul_one] using
    (norm_sum_initialLabelCutOperator_le B (frequentVisitWeight as.length) 1
      (norm_frequentVisitWeight_le _) as)

theorem norm_canonicalFinalLabelBlock_le [Nonempty L] (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    ‖canonicalFinalLabelBlock B E as‖ ≤
      ((as.length : ℝ) + 1) * (Real.sqrt (B.card : ℝ) * (((as.length : ℝ) + 2) * 2) *
        (as.map reducedMatrixNorm).prod) := by
  unfold canonicalFinalLabelBlock
  refine (norm_contractive_sandwich _ _ _ ?_ ?_).trans ?_
  · exact norm_matrixEndpointExtend_le _
  · exact norm_matrixRelabelEndpoints_le _ _
  · simpa only [mul_one] using
    (norm_sum_finalLabelCutOperator_le B (frequentVisitWeight as.length) 1
      (norm_frequentVisitWeight_le _) as)

variable {H : Type*}

/-- Select a single label fiber, leaving the group variable untouched. -/
def oneEndpointEmbedding (G : Type*) (d : H) : G ↪ (G × H) :=
  ⟨fun g => (g,d), fun _ _ h => congrArg Prod.fst h⟩

/-- Put the fully collapsed visit sum in the old scalar corner. -/
noncomputable def canonicalScalarBlock (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) →L[ℂ]
      PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) :=
  (matrixEndpointExtend (oldEndpointEmbedding G {D // D ∈ E})).comp
    ((summedVisitOperator B (frequentVisitWeight as.length) as).comp
      (matrixEndpointRestrict (oldEndpointEmbedding G {D // D ∈ E})))

theorem norm_canonicalScalarBlock_le [Nonempty L] (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) :
    ‖canonicalScalarBlock B E as‖ ≤
      (B.card : ℝ) * ((as.length : ℝ) + 1) *
        (1 + 4 * ((as.length : ℝ) + 1) * ((as.length : ℝ) + 2)) *
        (as.map reducedMatrixNorm).prod := by
  unfold canonicalScalarBlock
  refine (norm_contractive_sandwich _ _ _ ?_ ?_).trans ?_
  · exact norm_matrixEndpointExtend_le _
  · exact norm_matrixEndpointRestrict_le _
  · simpa only [mul_one] using
      (norm_summedVisitOperator_le B (frequentVisitWeight as.length)
        (frequentVisitWeight_zero _) 1 (norm_frequentVisitWeight_le _) as)

open scoped unitInterval in
/-- Actual signed correction: place the difference of the ordinary
chain and collapsed visit sum between the rotated column and row.
Their coefficients are real, so the conjugate row has the same weights. -/
noncomputable def canonicalCorrectionBlock (B : Finset L) (as : List (Matrix M M (GroupAlgebra G)))
    (o special : H) (t : I) :
    PiLp 2 (fun _ : M => L2Group (G × H)) →L[ℂ] PiLp 2 (fun _ : M => L2Group (G × H)) :=
  let a : ℂ := trajectoryOldAmplitude t
  let b : ℂ := trajectoryNewAmplitude t
  let U : PiLp 2 (fun _ : M => L2Group G) →L[ℂ] PiLp 2 (fun _ : M => L2Group (G × H)) :=
    a • matrixEndpointExtend (oneEndpointEmbedding G o) +
      b • matrixEndpointExtend (oneEndpointEmbedding G special)
  let V : PiLp 2 (fun _ : M => L2Group (G × H)) →L[ℂ] PiLp 2 (fun _ : M => L2Group G) :=
    a • matrixEndpointRestrict (oneEndpointEmbedding G o) +
      b • matrixEndpointRestrict (oneEndpointEmbedding G special)
  U.comp ((ordinaryMatrixChain as - summedVisitOperator B (frequentVisitWeight as.length) as).comp V)

private theorem norm_two_scaled_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (U V : A) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖a • U + b • V‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc
    _ ≤ 1 * 1 + 1 * 1 := add_le_add
      (mul_le_mul ha hU (norm_nonneg _) zero_le_one)
      (mul_le_mul hb hV (norm_nonneg _) zero_le_one)
    _ = _ := by norm_num

open scoped unitInterval in
/-- Even triangle-inequality bounds for the rotated row and column
suffice for (5.6), without using an exact norm-one rotation here. -/
theorem norm_canonicalCorrectionBlock_le [Nonempty L]
    (B : Finset L) (as : List (Matrix M M (GroupAlgebra G))) (o special : H) (t : I) :
    ‖canonicalCorrectionBlock B as o special t‖ ≤
      4 * (1 + (B.card : ℝ) * ((as.length : ℝ) + 1) *
        (1 + 4 * ((as.length : ℝ) + 1) * ((as.length : ℝ) + 2))) *
        (as.map reducedMatrixNorm).prod := by
  unfold canonicalCorrectionBlock
  dsimp only
  have ha : ‖(trajectoryOldAmplitude t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_trajectoryOldAmplitude_le t
  have hb : ‖(trajectoryNewAmplitude t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_trajectoryNewAmplitude_le t
  have hExt := norm_two_scaled_le _ _ ha hb (matrixEndpointExtend («I» := M) (oneEndpointEmbedding G o))
    (matrixEndpointExtend (oneEndpointEmbedding G special))
    (norm_matrixEndpointExtend_le _) (norm_matrixEndpointExtend_le _)
  have hRes := norm_two_scaled_le _ _ ha hb (matrixEndpointRestrict («I» := M) (oneEndpointEmbedding G o))
    (matrixEndpointRestrict (oneEndpointEmbedding G special))
    (norm_matrixEndpointRestrict_le _) (norm_matrixEndpointRestrict_le _)
  have hOrd := norm_ordinaryMatrixChain_le as
  have hSum := norm_summedVisitOperator_le B (frequentVisitWeight as.length)
    (frequentVisitWeight_zero _) 1 (norm_frequentVisitWeight_le _) as
  have hD := (norm_sub_le _ _).trans (add_le_add hOrd hSum)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul hExt ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hD hRes (norm_nonneg _) ((norm_nonneg _).trans hD))) (norm_nonneg _)
    (by norm_num)).trans_eq ?_
  ring

open scoped unitInterval in
/-- The proposed block assembly on the common endpoint space. Its
identification with the original grouped kernel is separate from its bound. -/
noncomputable def canonicalBlockAssembly (B E : Finset L) (as : List (Matrix M M (GroupAlgebra G)))
    (special : {D // D ∈ E}) (t : I) :
    PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) →L[ℂ]
      PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E})) :=
  let a : ℂ := trajectoryOldAmplitude t
  let b : ℂ := trajectoryNewAmplitude t
  (b * b) • canonicalTwoLabelBlock B E as +
    (a * b) • canonicalInitialLabelBlock B E as + (a * b) • canonicalFinalLabelBlock B E as +
    (a * a) • canonicalScalarBlock B E as +
    (trajectoryCorrection t : ℂ) • canonicalCorrectionBlock B as none (some special) t

private theorem norm_scale_le_of_norm_le_one {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (c : ℂ) (hc : ‖c‖ ≤ 1) (U : A) : ‖c • U‖ ≤ ‖U‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

open scoped unitInterval in
theorem norm_canonicalBlockAssembly_le [Nonempty L]
    (B E : Finset L) (as : List (Matrix M M (GroupAlgebra G))) (special : {D // D ∈ E}) (t : I) :
    ‖canonicalBlockAssembly B E as special t‖ ≤
      100 * ((as.length : ℝ) + 2) ^ 3 * (1 + (B.card : ℝ)) *
        (as.map reducedMatrixNorm).prod := by
  let a : ℂ := trajectoryOldAmplitude t
  let b : ℂ := trajectoryNewAmplitude t
  let c : ℂ := trajectoryCorrection t
  have ha : ‖a‖ ≤ 1 := by
    change ‖(trajectoryOldAmplitude t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_trajectoryOldAmplitude_le t
  have hb : ‖b‖ ≤ 1 := by
    change ‖(trajectoryNewAmplitude t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_trajectoryNewAmplitude_le t
  have hc : ‖c‖ ≤ 1 := by
    change ‖(trajectoryCorrection t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trajectoryCorrection_bounds t).1]
    exact (trajectoryCorrection_bounds t).2
  have hprod (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hx hy (norm_nonneg _) zero_le_one
  have h₂ := (norm_scale_le_of_norm_le_one (b*b) (hprod b b hb hb) _).trans
    (norm_canonicalTwoLabelBlock_le B E as)
  have hL := (norm_scale_le_of_norm_le_one (a*b) (hprod a b ha hb) _).trans
    (norm_canonicalInitialLabelBlock_le B E as)
  have hR := (norm_scale_le_of_norm_le_one (a*b) (hprod a b ha hb) _).trans
    (norm_canonicalFinalLabelBlock_le B E as)
  have h₀ := (norm_scale_le_of_norm_le_one (a*a) (hprod a a ha ha) _).trans
    (norm_canonicalScalarBlock_le B E as)
  have hC := (norm_scale_le_of_norm_le_one c hc _).trans
    (norm_canonicalCorrectionBlock_le B as none (some special) t)
  let Q := (as.length : ℝ) + 2
  let B' := (B.card : ℝ)
  let P := (as.map reducedMatrixNorm).prod
  have hP : 0 ≤ P := List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  have hq : (as.length : ℝ) + 1 = Q - 1 := by dsimp [Q]; ring
  unfold canonicalBlockAssembly
  change ‖(b*b) • _ + (a*b) • _ + (a*b) • _ + (a*a) • _ + c • _‖ ≤ _
  calc
    _ ≤ Q * P + ((Q - 1) * (Real.sqrt B' * (Q * 2) * P)) +
        ((Q - 1) * (Real.sqrt B' * (Q * 2) * P)) +
        (B' * (Q - 1) * (1 + 4 * (Q - 1) * Q) * P) +
        (4 * (1 + B' * (Q - 1) * (1 + 4 * (Q - 1) * Q)) * P) := by
      rw [hq] at hL hR h₀ hC
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add h₂ hL)) hR)) h₀)) hC)
    _ = (Q + 2 * ((Q - 1) * (Real.sqrt B' * (Q * 2))) +
        5 * (B' * (Q - 1) * (1 + 4 * (Q - 1) * Q)) + 4) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (frequent_block_norm_budget as.length B.card) hP

end BC4lean.SL3Z
