import BC4lean.SL3ZFrequentVisitMask

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The four endpoint blocks and signed rank-one correction of (5.3) -/

namespace BC4lean.SL3Z

open scoped BigOperators Matrix.Norms.L2Operator unitInterval Classical

variable {J L : Type*} [Fintype J] [DecidableEq J]

noncomputable def trajectoryOldAmplitude (t : I) : ℝ :=
  if t.val ≤ 1 / 2 then Real.cos (Real.pi * t.val) else 0

noncomputable def trajectoryNewAmplitude (t : I) : ℝ :=
  if t.val ≤ 1 / 2 then Real.sin (Real.pi * t.val) else 1

omit [Fintype J] in
theorem trajectoryVector_amplitudes (o d : J) (t : I) :
    trajectoryVector o d t =
      (trajectoryOldAmplitude t : ℂ) • trajectoryBasis o +
        (trajectoryNewAmplitude t : ℂ) • trajectoryBasis d := by
  by_cases h : t.val ≤ 1 / 2
  · simp only [trajectoryVector, trajectoryOldAmplitude, trajectoryNewAmplitude, if_pos h]
  · simp only [trajectoryVector, trajectoryOldAmplitude, trajectoryNewAmplitude, if_neg h,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add]

theorem abs_trajectoryOldAmplitude_le (t : I) : |trajectoryOldAmplitude t| ≤ 1 := by
  unfold trajectoryOldAmplitude
  split
  · exact Real.abs_cos_le_one _
  · norm_num

theorem abs_trajectoryNewAmplitude_le (t : I) : |trajectoryNewAmplitude t| ≤ 1 := by
  unfold trajectoryNewAmplitude
  split
  · exact Real.abs_sin_le_one _
  · norm_num

noncomputable def trajectoryMatrixUnit (d e : J) : Matrix J J ℂ :=
  trajectoryOuter (trajectoryBasis d) (trajectoryBasis e)

theorem trajectoryOuter_expand_amplitudes (o d e : J) (t : I) :
    let a : ℂ := trajectoryOldAmplitude t
    let b : ℂ := trajectoryNewAmplitude t
    trajectoryOuter (trajectoryVector o d t) (trajectoryVector o e t) =
      (a * a) • trajectoryMatrixUnit o o + (a * b) • trajectoryMatrixUnit d o +
      (a * b) • trajectoryMatrixUnit o e + (b * b) • trajectoryMatrixUnit d e := by
  rw [trajectoryVector_amplitudes o d, trajectoryVector_amplitudes o e]
  ext i j
  simp only [trajectoryOuter_apply, trajectoryMatrixUnit, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem trajectoryAuxMatrix_expand_blocks (R : Finset L) (left right : L → J)
    (o special : J) (t : I) :
    let a : ℂ := trajectoryOldAmplitude t
    let b : ℂ := trajectoryNewAmplitude t
    let c : ℂ := trajectoryCorrection t
    let U := trajectoryOuter (trajectoryVector o special t) (trajectoryVector o special t)
    trajectoryAuxMatrix R left right o special t =
      (a * a * (R.card : ℂ)) • trajectoryMatrixUnit o o +
      (a * b) • (∑ z ∈ R, trajectoryMatrixUnit (left z) o) +
      (a * b) • (∑ z ∈ R, trajectoryMatrixUnit o (right z)) +
      (b * b) • (∑ z ∈ R, trajectoryMatrixUnit (left z) (right z)) +
      c • (U - (R.card : ℂ) • U) := by
  simp_rw [trajectoryAuxMatrix, trajectoryOuter_expand_amplitudes o (left _) (right _) t,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

end BC4lean.SL3Z
