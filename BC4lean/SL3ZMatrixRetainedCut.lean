import BC4lean.SL3ZMatrixCutCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The analytic bound with both labels retained and an old matrix index -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {I H G L : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

@[simp] theorem matrixTensorOperator_one_apply (T : H →L[ℂ] H)
    (ξ : PiLp 2 (fun _ : I => H)) (i : I) :
    matrixTensorOperator (1 : Matrix I I ℂ) T ξ i = T (ξ i) := by
  rw [matrixTensorOperator_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Acting only in the auxiliary Hilbert factor has no matrix-size loss. -/
theorem norm_matrixTensorOperator_one_le (T : H →L[ℂ] H) :
    ‖matrixTensorOperator (1 : Matrix I I ℂ) T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖matrixTensorOperator (1 : Matrix I I ℂ) T ξ i‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖ξ i‖ ^ 2
  rw [matrixTensorOperator_one_apply, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (T.le_opNorm _)

variable [Group G] [MulAction G L]

/-- Phase insertion multiplies old regular matrix operators without unbundling
their coefficients or losing their cancellations. -/
noncomputable def matrixPhaseKernelChain (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) :
    List (Matrix I I (GroupAlgebra G)) →
    PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L))
  | [] => matrixTensorOperator 1 (wordPhaseCLM B z hz [])
  | a :: as => (matrixTensorOperator 1 (wordPhaseCLM B z hz [])).comp
    ((matrixAction (Matrix.of fun i j => integrateLabelShift diagonalLabelShift (a i j))).comp
      (matrixPhaseKernelChain B z hz as))

/-- An arbitrarily long chain has the product bound in the original old
matrix reduced norms, uniformly in the size of the auxiliary label set. -/
theorem norm_matrixPhaseKernelChain_le [Nonempty L] (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖matrixPhaseKernelChain B z hz as‖ ≤ (as.map reducedMatrixNorm).prod := by
  have hP : ‖matrixTensorOperator (1 : Matrix I I ℂ) (wordPhaseCLM (G := G) B z hz [])‖ ≤ 1 :=
    (norm_matrixTensorOperator_one_le _).trans (norm_wordPhaseCLM_le B z hz [])
  induction as with
  | nil => exact hP
  | cons a as ih =>
    rw [matrixPhaseKernelChain, List.map_cons, List.prod_cons]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hA := ContinuousLinearMap.opNorm_comp_le
      (matrixAction (Matrix.of fun i j => integrateLabelShift (X := L) diagonalLabelShift (a i j)))
      (matrixPhaseKernelChain B z hz as)
    calc
      _ ≤ 1 * (‖matrixAction (Matrix.of fun i j => integrateLabelShift (X := L) diagonalLabelShift
          (a i j))‖ * ‖matrixPhaseKernelChain B z hz as‖) :=
        mul_le_mul hP hA (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_mul, norm_matrixAction_diagonal_eq_reduced]
        exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

variable {N : ℕ} [NeZero N]

private theorem matrixStdChar_norm (k : ZMod N) : ‖ZMod.stdAddChar k‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle k)

/-- The Fourier-assembled chain with the full old matrix index. -/
noncomputable def matrixMaskKernelChain (B : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) :
    PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L)) :=
  ∑ k : ZMod N, visitFourierCoeff f k • matrixPhaseKernelChain B (ZMod.stdAddChar k)
    (matrixStdChar_norm k) as

/-- The dominant retained-label factor `N·M`, with a product of genuine old
matrix reduced norms. To apply this to (5.6), match this operator to the
tuple expression and separately verify the endpoint collapses. -/
theorem norm_matrixMaskKernelChain_le [Nonempty L] (B : Finset L) (f : ZMod N → ℂ) (M : ℝ)
    (hM : ∀ v, ‖f v‖ ≤ M) (as : List (Matrix I I (GroupAlgebra G))) :
    ‖matrixMaskKernelChain B f as‖ ≤ ((N : ℝ) * M) * (as.map reducedMatrixNorm).prod := by
  apply norm_visitFourier_phaseSum_le f M _ hM
  · exact List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  · intro k
    exact norm_matrixPhaseKernelChain_le B _ _ as

end BC4lean.SL3Z
