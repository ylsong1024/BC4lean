import BC4lean.SL3ZMatrixWeight
import BC4lean.SL3ZUnconditionalRingNorm
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Submultiplicativity of the manuscript's actual matrix unconditional norm -/

namespace BC4lean.SL3Z
open scoped BigOperators Matrix.Norms.L2Operator Classical

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

/-- The complex matrix coefficient at a single group element. -/
def coefficientMatrix (a : Matrix I I (GroupAlgebra G)) (g : G) : Matrix I I ℂ :=
  Matrix.of fun i j => (a i j).coeff g

omit [Group G] in
theorem support_entry_subset_matrixWeight (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    (a i j).coeff.support ⊆ (matrixWeight a).support := by
  intro g hg
  rw [Finsupp.mem_support_iff] at hg ⊢
  rw [matrixWeight_apply]
  intro hn
  have hm : coefficientMatrix a g = 0 := norm_eq_zero.mp hn
  exact hg (congrArg (fun m : Matrix I I ℂ => m i j) hm)

/-- Expand multiplication in terms of complex coefficient matrices on
the common group supports of the two input matrices. -/
theorem coefficientMatrix_mul (a b : Matrix I I (GroupAlgebra G)) (g : G) :
    coefficientMatrix (a * b) g =
      ∑ u ∈ (matrixWeight a).support, ∑ v ∈ (matrixWeight b).support,
        if u * v = g then coefficientMatrix a u * coefficientMatrix b v else 0 := by
  classical
  apply Matrix.ext
  intro i j
  have h (k : I) : ((a i k) * (b k j)).coeff g =
      ∑ u ∈ (matrixWeight a).support, ∑ v ∈ (matrixWeight b).support,
        if u * v = g then (a i k).coeff u * (b k j).coeff v else 0 := by
    rw [MonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    calc
      _ = ∑ u ∈ (a i k).coeff.support, ∑ v ∈ (matrixWeight b).support,
          if u * v = g then (a i k).coeff u * (b k j).coeff v else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_subset (support_entry_subset_matrixWeight b k j)
        intro v _ hv
        rw [Finsupp.notMem_support_iff.mp hv]
        simp
      _ = _ := by
        apply Finset.sum_subset (support_entry_subset_matrixWeight a i k)
        intro u _ hu
        rw [Finsupp.notMem_support_iff.mp hu]
        simp
  simp only [coefficientMatrix, Matrix.of_apply, Matrix.mul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.sum_apply, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : u * v = g <;> simp [huv, Matrix.mul_apply]

/-- The operator norm of each product coefficient is bounded by the positive
scalar convolution of the two operator-norm weights. -/
theorem matrixWeight_mul_le (a b : Matrix I I (GroupAlgebra G)) (g : G) :
    matrixWeight (a * b) g ≤ realConvolve (matrixWeight a) (matrixWeight b) g := by
  classical
  change ‖coefficientMatrix (a * b) g‖ ≤ _
  rw [coefficientMatrix_mul]
  simp only [realConvolve, MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  by_cases h : u * v = g
  · rw [if_pos h, if_pos h]
    exact norm_mul_le (coefficientMatrix a u) (coefficientMatrix b v)
  · simp only [h, if_false, norm_zero, le_refl]

theorem matrixUnconditionalNorm_mul_le (a b : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm (a * b) ≤ matrixUnconditionalNorm a * matrixUnconditionalNorm b := by
  unfold matrixUnconditionalNorm
  refine (reducedNorm_realKernel_mono (fun g => by rw [matrixWeight_apply]; exact norm_nonneg _)
    (matrixWeight_mul_le a b)).trans ?_
  rw [realKernel_realConvolve]
  exact reducedNorm_mul_le _ _

omit [Fintype I] [DecidableEq I] in
@[simp] theorem coefficientMatrix_add (a b : Matrix I I (GroupAlgebra G)) (g : G) :
    coefficientMatrix (a + b) g = coefficientMatrix a g + coefficientMatrix b g := by
  ext i j
  simp [coefficientMatrix]

theorem matrixUnconditionalNorm_add_le (a b : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm (a + b) ≤ matrixUnconditionalNorm a + matrixUnconditionalNorm b := by
  have h : realKernel (matrixWeight a + matrixWeight b) =
      realKernel (matrixWeight a) + realKernel (matrixWeight b) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp
  unfold matrixUnconditionalNorm
  refine (reducedNorm_realKernel_mono (fun g => by rw [matrixWeight_apply]; exact norm_nonneg _)
    (q := matrixWeight a + matrixWeight b) ?_).trans ?_
  · intro g
    change ‖coefficientMatrix (a + b) g‖ ≤ ‖coefficientMatrix a g‖ + ‖coefficientMatrix b g‖
    rw [coefficientMatrix_add]
    exact norm_add_le _ _
  · rw [h]
    exact reducedNorm_add_le _ _

@[simp] theorem matrixUnconditionalNorm_smul (z : ℂ) (a : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm (z • a) = ‖z‖ * matrixUnconditionalNorm a := by
  have hcoef (g : G) : coefficientMatrix (z • a) g = z • coefficientMatrix a g := by
    ext i j
    simp [coefficientMatrix]
  have h : realKernel (matrixWeight (z • a)) = (‖z‖ : ℂ) • realKernel (matrixWeight a) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp only [coeff_realKernel, MonoidAlgebra.coeff_smul]
    change (‖coefficientMatrix (z • a) g‖ : ℂ) = (‖z‖ : ℂ) * (‖coefficientMatrix a g‖ : ℂ)
    rw [hcoef, norm_smul, Complex.ofReal_mul]
  unfold matrixUnconditionalNorm
  rw [h, reducedNorm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

@[simp] theorem matrixUnconditionalNorm_star (a : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm (star a) = matrixUnconditionalNorm a := by
  have hcoef (g : G) : coefficientMatrix (star a) g =
      (coefficientMatrix a g⁻¹).conjTranspose := by
    ext i j
    simp [coefficientMatrix, GroupAlgebra.coeff_star, Matrix.star_apply]
  have h : realKernel (matrixWeight (star a)) = star (realKernel (matrixWeight a)) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp only [coeff_realKernel, GroupAlgebra.coeff_star, Complex.star_def, Complex.conj_ofReal]
    change (‖coefficientMatrix (star a) g‖ : ℂ) = (‖coefficientMatrix a g⁻¹‖ : ℂ)
    rw [hcoef, Matrix.l2_opNorm_conjTranspose]
  simp only [matrixUnconditionalNorm, h, reducedNorm_star]

@[simp] theorem matrixUnconditionalNorm_zero :
    matrixUnconditionalNorm (0 : Matrix I I (GroupAlgebra G)) = 0 := by
  simpa only [zero_smul, norm_zero, zero_mul] using
    matrixUnconditionalNorm_smul (0 : ℂ) (0 : Matrix I I (GroupAlgebra G))

@[simp] theorem matrixUnconditionalNorm_eq_zero (a : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hle := scalarUnconditionalNorm_le_matrix a i j
    rw [h] at hle
    exact (unconditionalScalarNorm_eq_zero _).mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl
    exact matrixUnconditionalNorm_zero

/-- The true matrix unconditional norm is a ring norm, not just an equivalent
matrix-size dependent collection of estimates. -/
noncomputable def matrixUnconditionalRingNorm : RingNorm (Matrix I I (GroupAlgebra G)) where
  toFun := matrixUnconditionalNorm
  map_zero' := matrixUnconditionalNorm_zero
  add_le' := matrixUnconditionalNorm_add_le
  mul_le' := matrixUnconditionalNorm_mul_le
  neg' a := by simpa using matrixUnconditionalNorm_smul (-1 : ℂ) a
  eq_zero_of_map_eq_zero' a := (matrixUnconditionalNorm_eq_zero a).mp

end BC4lean.SL3Z
