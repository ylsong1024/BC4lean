import BC4lean.SL3ZCanonicalBlockCoefficients

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-! # Apply the auxiliary block formula inside the original word sum -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical unitInterval

variable {M J L : Type*} [Fintype M] [Fintype J] [DecidableEq J]

/-- One row of the auxiliary matrix, evaluated against the old
coefficient row and the input values at a fixed group coordinate. -/
noncomputable def auxiliaryRowEval (a : M → ℂ) (w : M → J → ℂ) (d : J) :
    Matrix J J ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ kl : M × J, a kl.1 * A d kl.2 * w kl.1 kl.2
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro kl _
    ring

theorem auxiliaryRowEval_matrixUnit (a : M → ℂ) (w : M → J → ℂ) (d i j : J) :
    auxiliaryRowEval a w d (trajectoryMatrixUnit i j) =
      if d = i then ∑ k : M, a k * w k j else 0 :=
  sum_matrix_unit_row a w i j d

theorem auxiliaryRowEval_correction (a : M → ℂ) (w : M → J → ℂ)
    (o special d : J) (t : I) :
    auxiliaryRowEval a w d
      (trajectoryOuter (trajectoryVector o special t) (trajectoryVector o special t)) =
        correctionCoordinate o special t d * (∑ k : M, a k *
          ((trajectoryOldAmplitude t : ℂ) * w k o + (trajectoryNewAmplitude t : ℂ) * w k special)) :=
  sum_trajectoryCorrection_row a w o special d t

/-- The row of the original coefficient, in the exact four-block
form plus the signed correction. The row functional is linear, so no
triangle inequality or coefficientwise estimate is involved here. -/
theorem auxiliaryRowEval_trajectoryAuxMatrix (a : M → ℂ) (w : M → J → ℂ)
    (R : Finset L) (left right : L → J) (o special d : J) (t : I) :
    let A : ℂ := trajectoryOldAmplitude t
    let B : ℂ := trajectoryNewAmplitude t
    let C : ℂ := trajectoryCorrection t
    let row (i j : J) := if d = i then ∑ k : M, a k * w k j else 0
    let corr := correctionCoordinate o special t d * (∑ k : M, a k *
      ((trajectoryOldAmplitude t : ℂ) * w k o + (trajectoryNewAmplitude t : ℂ) * w k special))
    auxiliaryRowEval a w d (trajectoryAuxMatrix R left right o special t) =
      (A * A * (R.card : ℂ)) * row o o +
      (A * B) * (∑ z ∈ R, row (left z) o) +
      (A * B) * (∑ z ∈ R, row o (right z)) +
      (B * B) * (∑ z ∈ R, row (left z) (right z)) +
      C * (1 - (R.card : ℂ)) * corr := by
  rw [trajectoryAuxMatrix_expand_blocks]
  simp only [map_add, map_sub, map_sum, LinearMap.map_smul, smul_eq_mul, auxiliaryRowEval_matrixUnit,
    auxiliaryRowEval_correction]
  ring

/-- A row at an actual endpoint sees exactly the trajectory with that
starting label, if that trajectory is frequent. -/
theorem sum_encodeEndpoint_row (R E : Finset L) (d : {D // D ∈ E}) (w : L → ℂ)
    (hE : R ⊆ E) :
    (∑ z ∈ R, if some d = encodeEndpoint E z then w z else 0) =
      if d.val ∈ R then w d.val else 0 := by
  have heq (z : L) (hz : z ∈ R) : some d = encodeEndpoint E z ↔ d.val = z := by
    rw [encodeEndpoint_mem E z (hE hz), Option.some.injEq]
    exact Subtype.ext_iff
  calc
    _ = ∑ z ∈ R, if d.val = z then w z else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : d.val = z
      · rw [if_pos ((heq z hz).mpr h), if_pos h]
      · rw [if_neg (h ∘ (heq z hz).mp), if_neg h]
    _ = _ := by simp

/-- The old auxiliary row is disjoint from the encoding of every
actually used label. -/
theorem none_ne_encodeEndpoint_of_mem (E : Finset L) (d : L) (hd : d ∈ E) :
    none ≠ encodeEndpoint E d := by
  rw [encodeEndpoint_mem E d hd]
  simp

end BC4lean.SL3Z
