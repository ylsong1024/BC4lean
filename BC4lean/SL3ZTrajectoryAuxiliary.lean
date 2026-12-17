import BC4lean.SL3ZFrequentTrajectories
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The actual auxiliary matrix family (5.3) -/

namespace BC4lean.SL3Z

open scoped BigOperators Matrix.Norms.L2Operator unitInterval Classical
open InnerProductSpace

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The standard Euclidean coordinate vector, not a vector in the label. -/
noncomputable def trajectoryBasis (D : J) : EuclideanSpace ℂ J :=
  EuclideanSpace.single D 1

@[simp] theorem norm_trajectoryBasis (D : J) : ‖trajectoryBasis D‖ = 1 := by
  simp [trajectoryBasis]

/-- The continuous vector used for a row or a column of (5.3). -/
noncomputable def trajectoryVector (o D : J) (t : I) : EuclideanSpace ℂ J :=
  if t.val ≤ 1 / 2 then
    (Real.cos (Real.pi * t.val) : ℂ) • trajectoryBasis o +
      (Real.sin (Real.pi * t.val) : ℂ) • trajectoryBasis D
  else trajectoryBasis D

omit [Fintype J] in
private theorem trajectoryVector_at_half (o D : J) (t : I) (h : t.val = 1 / 2) :
    (Real.cos (Real.pi * t.val) : ℂ) • trajectoryBasis o +
      (Real.sin (Real.pi * t.val) : ℂ) • trajectoryBasis D = trajectoryBasis D := by
  rw [h, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem continuous_trajectoryVector (o D : J) : Continuous (trajectoryVector o D) := by
  unfold trajectoryVector
  refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const
    (trajectoryVector_at_half o D)
  fun_prop

omit [Fintype J] in
@[simp] theorem trajectoryVector_zero (o D : J) : trajectoryVector o D 0 = trajectoryBasis o := by
  simp [trajectoryVector]

omit [Fintype J] in
@[simp] theorem trajectoryVector_one (o D : J) : trajectoryVector o D 1 = trajectoryBasis D := by
  unfold trajectoryVector
  rw [if_neg (show ¬((1 : I) : ℝ) ≤ 1 / 2 by norm_num)]

theorem norm_trajectoryVector (o D : J) (ho : D ≠ o) (t : I) : ‖trajectoryVector o D t‖ = 1 := by
  unfold trajectoryVector
  split
  · have hzero : inner ℂ (trajectoryBasis o) (trajectoryBasis D) = 0 := by
      simp [trajectoryBasis, EuclideanSpace.inner_single_left, Ne.symm ho]
    have hs : ‖(Real.cos (Real.pi * t.val) : ℂ) • trajectoryBasis o +
          (Real.sin (Real.pi * t.val) : ℂ) • trajectoryBasis D‖ ^ 2 = 1 ^ (2 : ℕ) := by
      have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (𝕜 := ℂ) ((Real.cos (Real.pi * t.val) : ℂ) • trajectoryBasis o)
        ((Real.sin (Real.pi * t.val) : ℂ) • trajectoryBasis D)
        (by simp [inner_smul_left, inner_smul_right, hzero])
      simp only [norm_smul, norm_trajectoryBasis, mul_one, Complex.norm_real] at hh
      rw [pow_two, hh, ← pow_two, ← pow_two]
      simp only [Real.norm_eq_abs, sq_abs, one_pow]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t.val)]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hs.le)
      ((sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hs.ge)
  · exact norm_trajectoryBasis D

/-- Matrix of a rank-one operator on the auxiliary Euclidean space. -/
noncomputable def trajectoryOuter (u v : EuclideanSpace ℂ J) : Matrix J J ℂ :=
  Matrix.toEuclideanLin.symm (rankOne ℂ u v)

theorem trajectoryOuter_apply (u v : EuclideanSpace ℂ J) (i j : J) :
    trajectoryOuter u v i j = u i * star (v j) := by
  rw [trajectoryOuter, symm_toEuclideanLin_rankOne]
  rfl

theorem norm_trajectoryOuter (u v : EuclideanSpace ℂ J) :
    ‖trajectoryOuter u v‖ = ‖u‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def, trajectoryOuter, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact norm_rankOne u v

theorem continuous_trajectoryOuter {Y : Type*} [TopologicalSpace Y]
    (u v : Y → EuclideanSpace ℂ J) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => trajectoryOuter (u t) (v t)) := by
  apply continuous_matrix
  intro i j
  simp only [trajectoryOuter_apply]
  exact ((PiLp.continuous_apply 2 (fun _ : J => ℂ) i).comp hu).mul (((PiLp.continuous_apply 2 (fun _ : J => ℂ) j).comp hv).star)

/-- The scalar for the special auxiliary entry. It is one in the first half
and decays linearly to zero in the second half. -/
noncomputable def trajectoryCorrection (t : I) : ℝ :=
  if t.val ≤ 1 / 2 then 1 else 2 - 2 * t.val

theorem continuous_trajectoryCorrection : Continuous trajectoryCorrection := by
  unfold trajectoryCorrection
  refine Continuous.if_le continuous_const (by fun_prop) continuous_subtype_val continuous_const ?_
  intro t ht
  rw [ht]
  norm_num

@[simp] theorem trajectoryCorrection_zero : trajectoryCorrection 0 = 1 := by
  simp [trajectoryCorrection]

@[simp] theorem trajectoryCorrection_one : trajectoryCorrection 1 = 0 := by
  norm_num [trajectoryCorrection]

theorem trajectoryCorrection_bounds (t : I) : 0 ≤ trajectoryCorrection t ∧ trajectoryCorrection t ≤ 1 := by
  unfold trajectoryCorrection
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · constructor
    · linarith [t.property.2]
    · linarith [not_le.mp (by assumption : ¬t.val ≤ 1 / 2)]

/-- The full auxiliary matrix (5.3), parameterized by the finite set of
frequent trajectories and their start and finish coordinates. -/
noncomputable def trajectoryAuxMatrix {L : Type*} (R : Finset L) (left right : L → J)
    (o special : J) (t : I) : Matrix J J ℂ :=
  (∑ z ∈ R, trajectoryOuter (trajectoryVector o (left z) t) (trajectoryVector o (right z) t)) +
    ((trajectoryCorrection t * (1 - (R.card : ℝ)) : ℝ) : ℂ) •
      trajectoryOuter (trajectoryVector o special t) (trajectoryVector o special t)

theorem continuous_trajectoryAuxMatrix {L : Type*} (R : Finset L) (left right : L → J)
    (o special : J) : Continuous (trajectoryAuxMatrix R left right o special) := by
  apply Continuous.add
  · exact continuous_finsetSum _ fun z _ => continuous_trajectoryOuter _ _
      (continuous_trajectoryVector o (left z)) (continuous_trajectoryVector o (right z))
  · exact (Complex.continuous_ofReal.comp
      (continuous_trajectoryCorrection.mul continuous_const)).smul
        (continuous_trajectoryOuter _ _ (continuous_trajectoryVector o special)
          (continuous_trajectoryVector o special))

/-- At the initial endpoint the multiplicities cancel to one fixed rank-one projection. -/
@[simp] theorem trajectoryAuxMatrix_zero {L : Type*} (R : Finset L) (left right : L → J)
    (o special : J) :
    trajectoryAuxMatrix R left right o special 0 =
      trajectoryOuter (trajectoryBasis o) (trajectoryBasis o) := by
  simp only [trajectoryAuxMatrix, trajectoryVector_zero, trajectoryCorrection_zero, one_mul,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
  have h : (R.card : ℂ) + ((1 - (R.card : ℝ) : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h, one_smul]

/-- At the final endpoint the auxiliary term disappears. -/
@[simp] theorem trajectoryAuxMatrix_one {L : Type*} (R : Finset L) (left right : L → J)
    (o special : J) :
    trajectoryAuxMatrix R left right o special 1 =
      ∑ z ∈ R, trajectoryOuter (trajectoryBasis (left z)) (trajectoryBasis (right z)) := by
  simp [trajectoryAuxMatrix]

/-- The pointwise operator norm bound in Lemma 5.1(ii), before relating the
number of trajectories to the number of small-height labels. -/
theorem norm_trajectoryAuxMatrix_le {L : Type*} (R : Finset L) (left right : L → J)
    (o special : J) (hstar : special ≠ o) (hleft : ∀ z ∈ R, left z ≠ o)
    (hright : ∀ z ∈ R, right z ≠ o) (t : I) :
    ‖trajectoryAuxMatrix R left right o special t‖ ≤ 1 + 2 * (R.card : ℝ) := by
  unfold trajectoryAuxMatrix
  have hs : ‖∑ z ∈ R, trajectoryOuter (trajectoryVector o (left z) t)
      (trajectoryVector o (right z) t)‖ ≤ (R.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ R, (1 : ℝ) := Finset.sum_le_sum fun z hz => by
        rw [norm_trajectoryOuter, norm_trajectoryVector _ _ (hleft z hz),
          norm_trajectoryVector _ _ (hright z hz), mul_one]
      _ = _ := by simp
  have hc : ‖(((trajectoryCorrection t * (1 - (R.card : ℝ))) : ℝ) : ℂ) •
      trajectoryOuter (trajectoryVector o special t) (trajectoryVector o special t)‖ ≤
        |1 - (R.card : ℝ)| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (trajectoryCorrection_bounds t).1, norm_trajectoryOuter,
      norm_trajectoryVector _ _ hstar, mul_one, mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) (trajectoryCorrection_bounds t).2
  have habs : |1 - (R.card : ℝ)| ≤ 1 + (R.card : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [show (0 : ℝ) ≤ R.card by positivity]
  calc
    _ ≤ (R.card : ℝ) + |1 - (R.card : ℝ)| := (norm_add_le _ _).trans (add_le_add hs hc)
    _ ≤ _ := by linarith

theorem norm_trajectoryAuxMatrix_le_small_labels {L : Type*} (R : Finset L)
    (left right : L → J) (o special : J) (hstar : special ≠ o)
    (hleft : ∀ z ∈ R, left z ≠ o) (hright : ∀ z ∈ R, right z ≠ o)
    (b : ℕ) (hR : R.card ≤ 2 * b) (t : I) :
    ‖trajectoryAuxMatrix R left right o special t‖ ≤ 1 + 4 * (b : ℝ) := by
  have hb : (R.card : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hR
  exact (norm_trajectoryAuxMatrix_le R left right o special hstar hleft hright t).trans
    (by linarith)

/-- Entrywise support propagation at the final endpoint. Choose the predicate
to be the transporter condition, including exclusion of the auxiliary labels. -/
theorem trajectoryAuxMatrix_endpoint_supported {L : Type*} (R : Finset L)
    (left right : L → J) (o special : J) (P : J → J → Prop)
    (hP : ∀ z ∈ R, P (left z) (right z)) (i j : J)
    (hne : trajectoryAuxMatrix R left right o special 1 i j ≠ 0) : P i j := by
  by_contra! h
  apply hne
  rw [trajectoryAuxMatrix_one, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases hi : i = left z
  · have hj : j ≠ right z := fun he => h (hi.symm ▸ he.symm ▸ hP z hz)
    simp [trajectoryOuter_apply, trajectoryBasis, PiLp.single_apply, hj]
  · simp [trajectoryOuter_apply, trajectoryBasis, PiLp.single_apply, hi]

/-- For a unique trajectory the correction is identically zero. -/
@[simp] theorem trajectoryAuxMatrix_singleton {L : Type*} (z : L)
    (left right : L → J) (o special : J) (t : I) :
    trajectoryAuxMatrix {z} left right o special t =
      trajectoryOuter (trajectoryVector o (left z) t) (trajectoryVector o (right z) t) := by
  simp [trajectoryAuxMatrix]

private theorem toCLM_trajectoryOuter (u v : EuclideanSpace ℂ J) :
    (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)) (trajectoryOuter u v) = rankOne ℂ u v := by
  apply ContinuousLinearMap.ext
  intro ξ
  change Matrix.toEuclideanLin (trajectoryOuter u v) ξ = _
  rw [trajectoryOuter, LinearEquiv.apply_symm_apply]
  rfl

/-- Adjacent rank-one pieces compose exactly when their middle unit vector agrees. -/
theorem trajectoryOuter_mul_of_norm_eq_one (u v w : EuclideanSpace ℂ J) (h : ‖v‖ = 1) :
    trajectoryOuter u v * trajectoryOuter v w = trajectoryOuter u w := by
  let T := (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)).toRingEquiv.toRingHom
  have hT (u v : EuclideanSpace ℂ J) : T (trajectoryOuter u v) = rankOne ℂ u v :=
    toCLM_trajectoryOuter u v
  apply (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)).injective
  change T (trajectoryOuter u v * trajectoryOuter v w) = T (trajectoryOuter u w)
  simp only [map_mul, hT]
  apply ContinuousLinearMap.ext
  intro ξ
  change rankOne ℂ u v (rankOne ℂ v w ξ) = rankOne ℂ u w ξ
  simp [h]

/-- Lemma 5.1(iv): compatible unique trajectories compose after the deformation. -/
theorem trajectoryAuxMatrix_comp_singletons {L : Type*} (a b c : L)
    (l₁ r₁ l₂ r₂ l₃ r₃ : L → J) (o special : J) (t : I)
    (hm : r₁ a = l₂ b) (hm₀ : r₁ a ≠ o) (hl : l₁ a = l₃ c) (hr : r₂ b = r₃ c) :
    trajectoryAuxMatrix {a} l₁ r₁ o special t * trajectoryAuxMatrix {b} l₂ r₂ o special t =
      trajectoryAuxMatrix {c} l₃ r₃ o special t := by
  simp only [trajectoryAuxMatrix_singleton, ← hm, ← hl, ← hr]
  exact trajectoryOuter_mul_of_norm_eq_one _ _ _ (norm_trajectoryVector o _ hm₀ t)

/-- Lemma 5.1(v): for a unique trajectory only its endpoints enter the matrix. -/
theorem trajectoryAuxMatrix_singleton_eq_of_endpoints {L : Type*} (a b : L)
    (l₁ r₁ l₂ r₂ : L → J) (o special : J) (t : I)
    (hl : l₁ a = l₂ b) (hr : r₁ a = r₂ b) :
    trajectoryAuxMatrix {a} l₁ r₁ o special t = trajectoryAuxMatrix {b} l₂ r₂ o special t := by
  simp [hl, hr]

end BC4lean.SL3Z
