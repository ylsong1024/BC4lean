import BC4lean.SL3ZRetainedCutEstimate
import BC4lean.SL3ZMatrixRingNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Keeping the ordered old matrix factors at the auxiliary cut -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {I H G X : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A matrix acting on the old index, tensored with the same operator on
each auxiliary Hilbert space coordinate. -/
noncomputable def matrixTensorOperator (A : Matrix I I ℂ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : I => H) →L[ℂ] PiLp 2 (fun _ : I => H) :=
  matrixAction (Matrix.of fun i j => A i j • T)

theorem matrixTensorOperator_apply (A : Matrix I I ℂ) (T : H →L[ℂ] H)
    (ξ : PiLp 2 (fun _ : I => H)) (i : I) :
    matrixTensorOperator A T ξ i = ∑ j, A i j • T (ξ j) := by
  simp only [matrixTensorOperator, matrixAction_apply, Matrix.of_apply, smul_apply]

/-- Both tensor factors multiply in their original order. In particular the
old coefficient product cannot be replaced by a product of entrywise norms. -/
theorem matrixTensorOperator_comp (A B : Matrix I I ℂ) (T U : H →L[ℂ] H) :
    (matrixTensorOperator A T).comp (matrixTensorOperator B U) =
      matrixTensorOperator (A * B) (T.comp U) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.comp_apply, matrixTensorOperator_apply, map_sum,
    map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [Group G] [MulAction G X]

/-- The genuine diagonal-label operator for one old matrix kernel, expanded
over the common support of its full matrix coefficients. -/
theorem diagonalMatrixOperator_coeff_expansion (a : Matrix I I (GroupAlgebra G)) :
    matrixAction (Matrix.of fun i j => integrateLabelShift (X := X) diagonalLabelShift (a i j)) =
      ∑ g ∈ (matrixWeight a).support, matrixTensorOperator (coefficientMatrix a g)
        (reindexL2 (diagonalLabelShift g)).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  change matrixAction (Matrix.of fun i j => integrateLabelShift (X := X) diagonalLabelShift
      (a i j)) ξ i = (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group (G × X)) i)
      ((∑ g ∈ (matrixWeight a).support, matrixTensorOperator (coefficientMatrix a g)
        (reindexL2 (diagonalLabelShift g)).toContinuousLinearEquiv.toContinuousLinearMap) ξ)
  simp only [matrixAction_apply, Matrix.of_apply, integrateLabelShift, sum_apply, map_sum,
    smul_apply, PiLp.proj_apply, matrixTensorOperator_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_subset (support_entry_subset_matrixWeight a i j)
  intro g _ hg
  rw [Finsupp.notMem_support_iff.mp hg, zero_smul]

end BC4lean.SL3Z
