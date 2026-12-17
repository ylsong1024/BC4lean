import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basis
import BC4lean.SL3ZPositiveKernel

import BC4lean.SL3ZEndpointEntryNorm
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Pointwise estimates for the matrix coefficient weight -/

namespace BC4lean.SL3Z

open scoped Matrix.Norms.L2Operator BigOperators ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every entry is bounded by the Euclidean operator norm. -/
theorem norm_entry_le_opNorm (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ I := PiLp.single 2 j 1
  have h : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hmul : Matrix.mulVec A (WithLp.ofLp x) = fun k => A k j := by
    simp only [x, PiLp.ofLp_single, Matrix.mulVec_single_one]
    rfl
  calc
    ‖A i j‖ ≤ ‖(EuclideanSpace.equiv I ℂ).symm (Matrix.mulVec A (WithLp.ofLp x))‖ := by
      rw [hmul]
      exact PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (fun k => A k j)) i
    _ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x
    _ = ‖A‖ := by rw [h, mul_one]

/-- A one-entry matrix has norm at most the absolute value of its entry. -/
theorem opNorm_single_le (i j : I) (c : ℂ) : ‖Matrix.single i j c‖ ≤ ‖c‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h : (Matrix.toEuclideanLin (Matrix.single i j c)) x =
      (PiLp.single 2 i (c * x j) : EuclideanSpace ℂ I) := by
    apply PiLp.ext
    intro k
    change (Matrix.mulVec (Matrix.single i j c) (WithLp.ofLp x)) k = _
    rw [Matrix.single_mulVec, PiLp.ofLp_single]
    simp [Function.update_apply, Pi.single_apply]
  change ‖(Matrix.toEuclideanLin (Matrix.single i j c)) x‖ ≤ _
  rw [h, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

/-- The Euclidean operator norm is no greater than the sum of absolute entries. -/
theorem opNorm_le_sum_entries (A : Matrix I I ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  calc
    ‖A‖ = ‖∑ i, ∑ j, Matrix.single i j (A i j)‖ := congrArg (fun T : Matrix I I ℂ => ‖T‖) (Matrix.matrix_eq_sum_single A)
    _ ≤ ∑ i, ‖∑ j, Matrix.single i j (A i j)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => opNorm_single_le i j (A i j))

variable {G : Type*} [Group G]

/-- The finite nonnegative kernel of pointwise matrix operator norms. -/
noncomputable def matrixWeight (a : Matrix I I (GroupAlgebra G)) : G →₀ ℝ := by
  classical
  let s : Finset G := Finset.univ.biUnion fun i : I =>
    Finset.univ.biUnion fun j : I => (a i j).coeff.support
  refine Finsupp.onFinset s (fun g => ‖Matrix.of (fun i j => (a i j).coeff g)‖) ?_
  intro g hg
  by_contra h
  apply hg
  have hz : Matrix.of (fun i j => (a i j).coeff g) = 0 := by
    apply Matrix.ext
    intro i j
    by_contra hn
    exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hn⟩⟩)
  rw [hz, norm_zero]

omit [Group G] in
@[simp] theorem matrixWeight_apply (a : Matrix I I (GroupAlgebra G)) (g : G) :
    matrixWeight a g = ‖Matrix.of (fun i j => (a i j).coeff g)‖ := rfl

/-- This uses the manuscript's operator-norm coefficient weight, not an ℓ¹ norm. -/
noncomputable def matrixUnconditionalNorm (a : Matrix I I (GroupAlgebra G)) : ℝ :=
  reducedNorm (realKernel (matrixWeight a))

private noncomputable def entryWeight (a : GroupAlgebra G) : G →₀ ℝ :=
  a.coeff.mapRange (fun z : ℂ => ‖z‖) norm_zero

omit [Group G] in
private theorem realKernel_entryWeight (a : GroupAlgebra G) :
    realKernel (entryWeight a) = Endpoint.absCoefficients a := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [entryWeight]

/-- Each scalar unconditional norm is bounded by the actual matrix norm. -/
theorem scalarUnconditionalNorm_le_matrix (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    Endpoint.unconditionalScalarNorm (a i j) ≤ matrixUnconditionalNorm a := by
  unfold Endpoint.unconditionalScalarNorm matrixUnconditionalNorm
  rw [← realKernel_entryWeight]
  exact reducedNorm_realKernel_mono (fun g => by change 0 ≤ ‖(a i j).coeff g‖; exact norm_nonneg _)
    (fun g => by
      simp only [entryWeight, Finsupp.mapRange_apply, matrixWeight_apply]
      exact norm_entry_le_opNorm (Matrix.of (fun i j => (a i j).coeff g)) i j)

private noncomputable def realKernelAddHom : (G →₀ ℝ) →+ GroupAlgebra G where
  toFun := realKernel
  map_zero' := by apply MonoidAlgebra.coeff_injective; ext g; simp
  map_add' f h := by apply MonoidAlgebra.coeff_injective; ext g; simp

/-- The actual matrix norm is bounded by the sum of scalar unconditional norms. -/
theorem matrixUnconditionalNorm_le_sum (a : Matrix I I (GroupAlgebra G)) :
    matrixUnconditionalNorm a ≤ ∑ i, ∑ j, Endpoint.unconditionalScalarNorm (a i j) := by
  classical
  let s : G →₀ ℝ := ∑ i, ∑ j, entryWeight (a i j)
  have h : ∀ g, matrixWeight a g ≤ s g := by
    intro g
    simp only [s, matrixWeight_apply, Finsupp.finsetSum_apply, entryWeight,
      Finsupp.mapRange_apply]
    exact opNorm_le_sum_entries (Matrix.of (fun i j => (a i j).coeff g))
  calc
    _ ≤ reducedNorm (realKernel s) :=
      reducedNorm_realKernel_mono (fun g => by rw [matrixWeight_apply]; exact norm_nonneg _) h
    _ = ‖∑ i, ∑ j, integratedRepresentation (Endpoint.absCoefficients (a i j))‖ := by
      change ‖integratedRepresentation (realKernelAddHom s)‖ = _
      simp only [s, map_sum]
      have hc (i j : I) : realKernelAddHom (entryWeight (a i j)) =
          Endpoint.absCoefficients (a i j) := realKernel_entryWeight _
      simp only [hc]
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)

/-- For one finite orbit block, stabilizer coordinates are bounded in both
directions in the manuscript's actual unconditional matrix norm. The constant
is the number of entries, not a claim of isometry for this matrix norm. -/
theorem matrixUnconditionalNorm_endpoint_comparison {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a : Endpoint.Block (G := G) (R := ℂ) label) :
    matrixUnconditionalNorm (Endpoint.blockCoords u a) ≤
      (Fintype.card I : ℝ) ^ 2 * matrixUnconditionalNorm (Endpoint.ambientBlock a) ∧
    matrixUnconditionalNorm (Endpoint.ambientBlock a) ≤
      (Fintype.card I : ℝ) ^ 2 * matrixUnconditionalNorm (Endpoint.blockCoords u a) := by
  have h (i j : I) : Endpoint.unconditionalScalarNorm (Endpoint.ambientBlock a i j) =
      Endpoint.unconditionalScalarNorm (Endpoint.blockCoords u a i j) :=
    Endpoint.unconditionalScalarNorm_endpointEntry (u i) (u j) (a i j)
  constructor
  · refine (matrixUnconditionalNorm_le_sum _).trans ?_
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, matrixUnconditionalNorm (Endpoint.ambientBlock a) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (h i j).symm.trans_le (scalarUnconditionalNorm_le_matrix _ i j)
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]
  · refine (matrixUnconditionalNorm_le_sum _).trans ?_
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, matrixUnconditionalNorm (Endpoint.blockCoords u a) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (h i j).trans_le (scalarUnconditionalNorm_le_matrix _ i j)
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

end BC4lean.SL3Z
