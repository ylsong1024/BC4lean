import BC4lean.SL3ZLabelAmplification
import BC4lean.SL3ZReducedMatrixNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Permutation absorption with the old matrix coordinate retained -/

namespace BC4lean.SL3Z

open scoped ENNReal

variable {I G X : Type*} [Fintype I] [DecidableEq I] [Group G]

/-- Applying the same linear isometry to each coordinate preserves the
finite Hilbert sum, rather than just the individual entry norms. -/
noncomputable def hilbertSumReindex {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (U : H ≃ₗᵢ[ℂ] K) :
    PiLp 2 (fun _ : I => H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => K) where
  toFun ξ := WithLp.toLp 2 (fun i => U (ξ i))
  invFun ξ := WithLp.toLp 2 (fun i => U.symm (ξ i))
  left_inv ξ := by apply PiLp.ext; intro i; exact U.symm_apply_apply (ξ i)
  right_inv ξ := by apply PiLp.ext; intro i; exact U.apply_symm_apply (ξ i)
  map_add' ξ η := by apply PiLp.ext; intro i; exact map_add U (ξ i) (η i)
  map_smul' c ξ := by apply PiLp.ext; intro i; exact map_smul U c (ξ i)
  norm_map' ξ := by
    have h : ‖(WithLp.toLp 2 (fun i : I => U (ξ i)) : PiLp 2 (fun _ : I => K))‖ ^ 2 =
        ‖ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl (fun i _ => by rw [show
        (WithLp.toLp 2 (fun i : I => U (ξ i))).ofLp i = U (ξ i) from rfl, U.norm_map])
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

theorem matrixAction_intertwines_hilbertSumReindex
    {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (U : H ≃ₗᵢ[ℂ] K)
    (A : Matrix I I (H →L[ℂ] H)) (B : Matrix I I (K →L[ℂ] K))
    (h : ∀ i j z, U (A i j z) = B i j (U z)) (ξ : PiLp 2 (fun _ : I => H)) :
    hilbertSumReindex (I := I) U (matrixAction A ξ) =
      matrixAction B (hilbertSumReindex (I := I) U ξ) := by
  apply PiLp.ext
  intro i
  change U (matrixAction A ξ i) = matrixAction B (hilbertSumReindex U ξ) i
  rw [matrixAction_apply, matrixAction_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ => h i j (ξ j))

/-- An exact norm comparison of operator matrices under a common unitary
intertwining all their entries. -/
theorem norm_matrixAction_of_common_unitary
    {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (U : H ≃ₗᵢ[ℂ] K)
    (A : Matrix I I (H →L[ℂ] H)) (B : Matrix I I (K →L[ℂ] K))
    (h : ∀ i j z, U (A i j z) = B i j (U z)) : ‖matrixAction B‖ = ‖matrixAction A‖ := by
  let T := hilbertSumReindex (I := I) U
  have hT (ξ : PiLp 2 (fun _ : I => H)) : T (matrixAction A ξ) = matrixAction B (T ξ) :=
    matrixAction_intertwines_hilbertSumReindex U A B h ξ
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    obtain ⟨η, rfl⟩ := T.surjective ξ
    rw [← hT, T.norm_map, T.norm_map]
    exact (matrixAction A).le_opNorm η
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    calc
      _ = ‖T (matrixAction A ξ)‖ := (T.norm_map _).symm
      _ = ‖matrixAction B (T ξ)‖ := congrArg norm (hT ξ)
      _ ≤ ‖matrixAction B‖ * ‖T ξ‖ := (matrixAction B).le_opNorm _
      _ = _ := by rw [T.norm_map]

/-- The old matrix index is unaffected by diagonal-label conjugation. -/
theorem norm_matrixAction_diagonal_eq_flat [MulAction G X] (a : Matrix I I (GroupAlgebra G)) :
    ‖matrixAction (Matrix.of (fun i j => integrateLabelShift (X := X) diagonalLabelShift (a i j)))‖ =
      ‖matrixAction (Matrix.of (fun i j => integrateLabelShift (X := X) flatLabelShift (a i j)))‖ :=
  norm_matrixAction_of_common_unitary (reindexL2 labelAbsorptionCoords) _ _
    (fun i j ξ => integrateLabelShift_intertwines (a i j) ξ)

/-- Restriction to one label retains all old matrix coordinates. -/
noncomputable def matrixLabelSlice (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (x : X) :
    PiLp 2 (fun _ : I => L2Group G) :=
  WithLp.toLp 2 (fun i => labelSlice (ξ i) x)

/-- Insert a finite matrix Hilbert vector at just one label. -/
noncomputable def matrixLabelVector (x : X) (ξ : PiLp 2 (fun _ : I => L2Group G)) :
    PiLp 2 (fun _ : I => L2Group (G × X)) :=
  WithLp.toLp 2 (fun i => labelVector x (ξ i))

omit [DecidableEq I] [Group G] in
private theorem matrixLabelSlice_norm_sq (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (x : X) :
    ‖matrixLabelSlice ξ x‖ ^ 2 = ∑ i, ‖labelSlice (ξ i) x‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

omit [DecidableEq I] [Group G] in
theorem norm_sq_matrixLabelSlices (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) :
    ‖ξ‖ ^ 2 = ∑' x, ‖matrixLabelSlice ξ x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [matrixLabelSlice_norm_sq, norm_sq_labelSlice]
  exact (Summable.tsum_finsetSum (fun i _ => summable_norm_sq_labelSlice (ξ i))).symm

omit [DecidableEq I] [Group G] in
private theorem summable_matrixLabelSlices (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) :
    Summable (fun x => ‖matrixLabelSlice ξ x‖ ^ 2) := by
  simp only [matrixLabelSlice_norm_sq]
  exact summable_sum fun i _ => summable_norm_sq_labelSlice (ξ i)

omit [DecidableEq I] [Group G] in
theorem norm_matrixLabelSlice_le (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (x : X) :
    ‖matrixLabelSlice ξ x‖ ≤ ‖ξ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [matrixLabelSlice_norm_sq, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_labelSlice_le (ξ i) x)

omit [DecidableEq I] [Group G] in
@[simp] theorem norm_matrixLabelVector (x : X) (ξ : PiLp 2 (fun _ : I => L2Group G)) :
    ‖matrixLabelVector x ξ‖ = ‖ξ‖ := by
  have h : ‖matrixLabelVector x ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun i _ => by
      change ‖labelVector x (ξ i)‖ ^ 2 = ‖ξ i‖ ^ 2
      rw [norm_labelVector])
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

omit [Fintype I] [DecidableEq I] [Group G] in
@[simp] theorem matrixLabelSlice_vector (x : X) (ξ : PiLp 2 (fun _ : I => L2Group G)) :
    matrixLabelSlice (matrixLabelVector x ξ) x = ξ := by
  apply PiLp.ext
  intro i
  exact labelSlice_labelVector x (ξ i)

private theorem matrixLabelSlice_flat (a : Matrix I I (GroupAlgebra G))
    (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (x : X) :
    matrixLabelSlice (matrixAction (Matrix.of fun i j => integrateLabelShift flatLabelShift
      (a i j)) ξ) x =
      matrixAction (Matrix.of fun i j => integratedRepresentation (a i j)) (matrixLabelSlice ξ x) := by
  apply PiLp.ext
  intro i
  change labelSliceLinear x (matrixAction _ ξ i) =
    matrixAction _ (matrixLabelSlice ξ x) i
  rw [matrixAction_apply, matrixAction_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ => labelSlice_integrateLabelShift_flat (a i j) (ξ j) x)

/-- The untwisted amplification preserves the actual matrix reduced norm. -/
theorem norm_matrixAction_flat_eq [Nonempty X] (a : Matrix I I (GroupAlgebra G)) :
    ‖matrixAction (Matrix.of (fun i j => integrateLabelShift (X := X) flatLabelShift (a i j)))‖ =
      reducedMatrixNorm a := by
  let T := matrixAction (Matrix.of (fun i j => integrateLabelShift (X := X) flatLabelShift (a i j)))
  let S := matrixAction (Matrix.of (fun i j => integratedRepresentation (a i j)))
  change ‖T‖ = ‖S‖
  have h (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (x : X) :
      matrixLabelSlice (T ξ) x = S (matrixLabelSlice ξ x) := matrixLabelSlice_flat a ξ x
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [norm_sq_matrixLabelSlices, mul_pow, norm_sq_matrixLabelSlices, ← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ (summable_matrixLabelSlices _) ?_
    · intro x
      rw [h, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (S.le_opNorm _)
    · exact (summable_matrixLabelSlices ξ).mul_left _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    obtain ⟨x⟩ := ‹Nonempty X›
    calc
      _ = ‖matrixLabelSlice (T (matrixLabelVector x ξ)) x‖ := by
        rw [h, matrixLabelSlice_vector]
      _ ≤ ‖T (matrixLabelVector x ξ)‖ := norm_matrixLabelSlice_le _ _
      _ ≤ ‖T‖ * ‖matrixLabelVector x ξ‖ := T.le_opNorm _
      _ = _ := by rw [norm_matrixLabelVector]

/-- The diagonal-label action preserves the whole reduced matrix norm.
This is the absorption input for the cut-phase argument in Section 5. -/
theorem norm_matrixAction_diagonal_eq_reduced [Nonempty X] [MulAction G X]
    (a : Matrix I I (GroupAlgebra G)) :
    ‖matrixAction (Matrix.of (fun i j => integrateLabelShift (X := X) diagonalLabelShift (a i j)))‖ =
      reducedMatrixNorm a :=
  (norm_matrixAction_diagonal_eq_flat a).trans (norm_matrixAction_flat_eq a)

end BC4lean.SL3Z
