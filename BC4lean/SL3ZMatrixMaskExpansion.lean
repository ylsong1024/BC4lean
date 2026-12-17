import BC4lean.SL3ZMatrixRetainedCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Matching the retained-label matrix operator to ordered tuples -/

namespace BC4lean.SL3Z
open scoped BigOperators ENNReal Classical

variable {I G L H : Type*} [Fintype I] [DecidableEq I] [Group G] [MulAction G L]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The auxiliary operator enters the matrix tensor complex-linearly. -/
noncomputable def matrixTensorSecond (A : Matrix I I ℂ) :
    (H →L[ℂ] H) →ₗ[ℂ] (PiLp 2 (fun _ : I => H) →L[ℂ] PiLp 2 (fun _ : I => H)) where
  toFun := matrixTensorOperator A
  map_add' T U := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply PiLp.ext
    intro i
    simp only [matrixTensorOperator_apply, add_apply, PiLp.add_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply PiLp.ext
    intro i
    simp only [matrixTensorOperator_apply, smul_apply, PiLp.smul_apply, Finset.smul_sum,
      RingHom.id_apply, smul_smul]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm])

/-- A tuple of group elements, one from the common coefficient support of
each old matrix factor. -/
noncomputable def matrixKernelWords : List (Matrix I I (GroupAlgebra G)) → Finset (List G)
  | [] => {[]}
  | a :: as => ((matrixWeight a).support ×ˢ matrixKernelWords as).image (fun p => p.1 :: p.2)

/-- The full complex matrix coefficient of an ordered tuple. -/
noncomputable def matrixKernelWordCoeff :
    List (Matrix I I (GroupAlgebra G)) → List G → Matrix I I ℂ
  | [], [] => 1
  | a :: as, g :: gs => coefficientMatrix a g * matrixKernelWordCoeff as gs
  | _, _ => 0

omit [Group G] in
private theorem matrixWordCons_injective : Function.Injective (fun p : G × List G => p.1 :: p.2) := by
  intro p q h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

/-- The phase chain has the exact expansion with full ordered matrix products,
rather than an expansion of the absolute values of the old entries. -/
theorem matrixPhaseKernelChain_expansion (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (as : List (Matrix I I (GroupAlgebra G))) :
    matrixPhaseKernelChain B z hz as =
      ∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (wordPhaseCLM B z hz gs) := by
  induction as with
  | nil => simp [matrixPhaseKernelChain, matrixKernelWords, matrixKernelWordCoeff]
  | cons a as ih =>
    rw [matrixPhaseKernelChain, diagonalMatrixOperator_coeff_expansion, ih, matrixKernelWords,
      Finset.sum_image matrixWordCons_injective.injOn, Finset.sum_product]
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro gs _
    rw [matrixKernelWordCoeff, wordPhaseCLM]
    simp only [← ContinuousLinearMap.comp_apply, matrixTensorOperator_comp, one_mul]
    rfl

variable {N : ℕ} [NeZero N]

/-- The finite Fourier sum is the same ordered tuple expansion with the
prescribed visit-count mask. -/
theorem matrixMaskKernelChain_expansion (B : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) :
    matrixMaskKernelChain B f as =
      ∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (wordVisitMaskCLM B f gs) := by
  simp only [matrixMaskKernelChain, matrixPhaseKernelChain_expansion, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro gs _
  change _ = matrixTensorSecond _ (wordVisitMaskCLM B f gs)
  rw [wordVisitMaskCLM, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (map_smul (matrixTensorSecond (matrixKernelWordCoeff as gs)) _ _).symm

/-- Componentwise equality with the grouped-word action carrying the two
endpoint labels, without loss of the old coefficient matrix. -/
theorem matrixMaskKernelChain_apply (B : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) (i : I) (x : G) (D : L) :
    matrixMaskKernelChain B f as ξ i (x, D) =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * f (wordVisitCount B gs D : ZMod N) *
          ξ j (gs.prod⁻¹ * x, gs.prod⁻¹ • D) := by
  rw [matrixMaskKernelChain_expansion]
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group (G × L)) i)
      ((∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (wordVisitMaskCLM B f gs)) ξ)) (x, D) = _
  simp only [sum_apply, map_sum, PiLp.proj_apply, matrixTensorOperator_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    wordVisitMaskCLM_apply, mul_assoc]

end BC4lean.SL3Z
