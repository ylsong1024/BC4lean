import BC4lean.SL3ZCutSegment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The original operators outside the telescoped middle segment -/

namespace BC4lean.SL3Z
open scoped BigOperators ENNReal Classical

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

/-- One old regular matrix is the finite sum over its full coefficient
matrices tensored with the ordinary regular shifts. -/
theorem ordinaryMatrixOperator_coeff_expansion (a : Matrix I I (GroupAlgebra G)) :
    matrixAction (Matrix.of fun i j => integratedRepresentation (a i j)) =
      ∑ g ∈ (matrixWeight a).support, matrixTensorOperator (coefficientMatrix a g)
        (regularOperator g) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  change matrixAction (Matrix.of fun i j => integratedRepresentation (a i j)) ξ i =
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group G) i)
      ((∑ g ∈ (matrixWeight a).support, matrixTensorOperator (coefficientMatrix a g)
        (regularOperator g)) ξ)
  simp only [matrixAction_apply, Matrix.of_apply, integratedRepresentation_sum, sum_apply, map_sum,
    smul_apply, PiLp.proj_apply, matrixTensorOperator_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_subset (support_entry_subset_matrixWeight a i j)
  intro g _ hg
  rw [Finsupp.notMem_support_iff.mp hg, zero_smul]

/-- Ordered product of original regular matrix operators, before any phase
or auxiliary label is added. -/
noncomputable def ordinaryMatrixChain :
    List (Matrix I I (GroupAlgebra G)) → PiLp 2 (fun _ : I => L2Group G) →L[ℂ]
      PiLp 2 (fun _ : I => L2Group G)
  | [] => 1
  | a :: as => (matrixAction (Matrix.of fun i j => integratedRepresentation (a i j))).comp
      (ordinaryMatrixChain as)

theorem norm_ordinaryMatrixChain_le (as : List (Matrix I I (GroupAlgebra G))) :
    ‖ordinaryMatrixChain as‖ ≤ (as.map reducedMatrixNorm).prod := by
  induction as with
  | nil =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro ξ
    simp [ordinaryMatrixChain]
  | cons a as ih =>
    rw [ordinaryMatrixChain, List.map_cons, List.prod_cons]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [Group G] in
private theorem matrixCons_injective : Function.Injective (fun p : G × List G => p.1 :: p.2) := by
  intro p q h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

private theorem regularOperator_comp_mul (a b : G) :
    (regularOperator a).comp (regularOperator b) = regularOperator (a * b) := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact (leftTranslate_mul a b ξ).symm

/-- Expanding the outside operators retains the same ordered tuples and
multiplies their group elements only after taking the original products. -/
theorem ordinaryMatrixChain_expansion (as : List (Matrix I I (GroupAlgebra G))) :
    ordinaryMatrixChain as =
      ∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (regularOperator gs.prod) := by
  induction as with
  | nil =>
    simp only [ordinaryMatrixChain, matrixKernelWords, matrixKernelWordCoeff, Finset.sum_singleton,
      List.prod_nil]
    apply ContinuousLinearMap.ext
    intro ξ
    apply PiLp.ext
    intro i
    rw [matrixTensorOperator_one_apply]
    exact (leftTranslate_one (ξ i)).symm
  | cons a as ih =>
    rw [ordinaryMatrixChain, ordinaryMatrixOperator_coeff_expansion, ih, matrixKernelWords,
      Finset.sum_image matrixCons_injective.injOn, Finset.sum_product]
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro gs _
    rw [← ContinuousLinearMap.comp_apply, matrixTensorOperator_comp, regularOperator_comp_mul,
      matrixKernelWordCoeff, List.prod_cons]

theorem ordinaryMatrixChain_apply (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (i : I) (x : G) :
    ordinaryMatrixChain as ξ i x =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * ξ j (gs.prod⁻¹ * x) := by
  rw [ordinaryMatrixChain_expansion]
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group G) i)
    ((∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
      (regularOperator gs.prod)) ξ)) x = _
  simp only [sum_apply, map_sum, PiLp.proj_apply, matrixTensorOperator_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    regularOperator_apply]

end BC4lean.SL3Z
