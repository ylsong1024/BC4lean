import BC4lean.SL3ZPolynomialIdempotent
import Mathlib.Analysis.Normed.Ring.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The exact defect-dependent polynomial of Section 6 -/

namespace BC4lean.SL3Z

open Matrix

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- The affine polynomial (1+(z-1)\rho) in (6.3). -/
def defectFactor (z : K) (ρ : R) : R := 1 + (z - 1) • ρ

/-- Formula (6.4) uses only the relation (zw=1). -/
theorem one_sub_defectFactor_mul (z w : K) (hzw : z * w = 1) (ρ : R) :
    1 - defectFactor z ρ * defectFactor w ρ = (-(2 - z - w)) • (ρ * ρ - ρ) := by
  have ha : (z - 1) * (w - 1) = 2 - z - w := by
    calc
      _ = z * w - z - w + 1 := by ring
      _ = _ := by rw [hzw]; ring
  have hb : (w - 1) + (z - 1) = -(2 - z - w) := by ring
  have hp : defectFactor z ρ * defectFactor w ρ =
      1 + ((w - 1) + (z - 1)) • ρ + ((z - 1) * (w - 1)) • (ρ * ρ) := by
    unfold defectFactor
    calc
      _ = 1 + ((w - 1) • ρ + (z - 1) • ρ) + ((z - 1) * (w - 1)) • (ρ * ρ) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_comm (w - 1) (z - 1)]
        abel
      _ = _ := by rw [← add_smul]
  rw [hp, ha, hb, smul_sub, neg_smul, neg_smul]
  abel

theorem one_sub_defectFactor_mul_reverse (z w : K) (hzw : z * w = 1) (ρ : R) :
    1 - defectFactor w ρ * defectFactor z ρ = (-(2 - z - w)) • (ρ * ρ - ρ) := by
  rw [one_sub_defectFactor_mul w z ((mul_comm w z).trans hzw) ρ]
  congr 1
  ring

/-- The four blocks of the new idempotent difference all contain the defect,
with no norm-smallness assumption. -/
theorem defectIndex_sub_reference (z w : K) (hzw : z * w = 1) (ρ : R) :
    indexIdempotent (defectFactor z ρ) (defectFactor w ρ) - indexReference =
      let q := (-(2 - z - w)) • (ρ * ρ - ρ)
      !![q ^ 2, q * (1 + q) * defectFactor w ρ; defectFactor z ρ * q, -(q ^ 2)] := by
  unfold indexIdempotent
  rw [one_sub_defectFactor_mul z w hzw, one_sub_defectFactor_mul_reverse z w hzw]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [indexReference]

theorem defectIndex_eq_reference_of_idempotent (z w : K) (hzw : z * w = 1)
    (ρ : R) (hρ : ρ * ρ = ρ) :
    indexIdempotent (defectFactor z ρ) (defectFactor w ρ) = indexReference := by
  apply sub_eq_zero.mp
  rw [defectIndex_sub_reference z w hzw, hρ, sub_self, smul_zero]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem defectIndex_eq_reference_at_basepoint (ρ : R) :
    indexIdempotent (defectFactor (1 : K) ρ) (defectFactor (1 : K) ρ) = indexReference := by
  apply sub_eq_zero.mp
  rw [defectIndex_sub_reference 1 1 (one_mul _) ρ]
  have h : (2 : K) - 1 - 1 = 0 := by ring
  simp only [h, neg_zero, zero_smul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- The reduced-sector defect estimate used in Lemma 6.1, for an idempotent
reference of norm at most one in any normed ring. -/
theorem norm_idempotent_defect_le {B : Type*} [NormedRing B] (e ρ : B) (ε : ℝ)
    (he : e * e = e) (he₁ : ‖e‖ ≤ 1) (hε : ‖ρ - e‖ ≤ ε) :
    ‖ρ * ρ - ρ‖ ≤ 3 * ε + ε ^ 2 := by
  let c := ρ - e
  have hc : ρ = e + c := by dsimp [c]; abel
  have hdef : ρ * ρ - ρ = e * c + c * e + c * c - c := by
    conv_lhs => rw [hc]
    noncomm_ring [he]
  have hn : 0 ≤ ε := (norm_nonneg _).trans hε
  have h₁ : ‖e * c‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right he₁ (norm_nonneg _)).trans
      (by simpa only [one_mul] using hε))
  have h₂ : ‖c * e‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left he₁ (norm_nonneg _)).trans
      (by simpa only [mul_one] using hε))
  have h₃ : ‖c * c‖ ≤ ε ^ 2 :=
    (norm_mul_le _ _).trans (by rw [← pow_two]; exact pow_le_pow_left₀ (norm_nonneg _) hε 2)
  rw [hdef]
  calc
    _ ≤ ((‖e * c‖ + ‖c * e‖) + ‖c * c‖) + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le (e * c + c * e) (c * c)).trans
          (add_le_add (norm_add_le (e * c) (c * e)) le_rfl)) le_rfl)
    _ ≤ ((ε + ε) + ε ^ 2) + ε := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) hε
    _ = _ := by ring

/-- Formula (6.2) as a two-parameter affine correction to a path. -/
def affineDefectPath (e : R) (a b : K → R) (τ t : K) : R :=
  e + (1 - τ) • (a t - e) + (1 - t) • (b τ - e - (1 - τ) • (b 0 - e))

@[simp] theorem affineDefectPath_initial (e : R) (a b : K → R) (t : K) :
    affineDefectPath e a b 0 t = a t := by
  simp [affineDefectPath]

theorem affineDefectPath_left (e : R) (a b : K → R) (h : a 0 = b 0) (τ : K) :
    affineDefectPath e a b τ 0 = b τ := by
  simp only [affineDefectPath, h, sub_zero, one_smul]
  abel

theorem affineDefectPath_terminal (e : R) (a b : K → R) (h : b 1 = e) (t : K) :
    affineDefectPath e a b 1 t = e := by
  simp [affineDefectPath, h]

@[simp] theorem affineDefectPath_right (e : R) (a b : K → R) (τ : K) :
    affineDefectPath e a b τ 1 = e + (1 - τ) • (a 1 - e) := by
  simp [affineDefectPath]

end BC4lean.SL3Z
