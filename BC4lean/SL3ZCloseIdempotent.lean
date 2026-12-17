import BC4lean.SL3ZPolynomialIdempotent
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Explicit similarity and paths for nearby idempotents -/

namespace BC4lean.SL3Z

open scoped unitInterval

section Algebra
variable {R S : Type*} [Ring R] [Ring S]

/-- The intertwiner appearing in (3.2). -/
def closeIntertwiner (p e : R) : R := 1 + (p - e) * (2 * e - 1)

theorem closeIntertwiner_intertwines (p e : R) (hp : p * p = p) (he : e * e = e) :
    p * closeIntertwiner p e = closeIntertwiner p e * e := by
  apply sub_eq_zero.mp
  rw [closeIntertwiner, idempotent_defect_intertwiner p e he, hp, sub_self, zero_mul]

@[simp] theorem map_closeIntertwiner (f : R →+* S) (p e : R) :
    f (closeIntertwiner p e) = closeIntertwiner (f p) (f e) := by
  have h₂ : f (2 : R) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [closeIntertwiner, h₂]

/-- Ring inversion respects maps on units, rather than on all ring elements. -/
theorem map_inverse_of_isUnit (f : R →+* S) (a : R) (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map f.toMonoidHom u)).symm

noncomputable def unitConjugate (u e : R) : R := u * e * Ring.inverse u

theorem unitConjugate_idempotent (u e : R) (hu : IsUnit u) (he : e * e = e) :
    unitConjugate u e * unitConjugate u e = unitConjugate u e := by
  obtain ⟨v, rfl⟩ := hu
  simp only [unitConjugate, Ring.inverse_unit, mul_assoc, ← mul_assoc (↑v⁻¹ : R),
    Units.inv_mul, one_mul, ← mul_assoc e, he]

theorem unitConjugate_closeIntertwiner (p e : R) (hp : p * p = p) (he : e * e = e)
    (hu : IsUnit (closeIntertwiner p e)) : unitConjugate (closeIntertwiner p e) e = p := by
  unfold unitConjugate
  rw [← closeIntertwiner_intertwines p e hp he, mul_assoc]
  obtain ⟨v, hv⟩ := hu
  rw [← hv, Ring.inverse_unit, Units.mul_inv, mul_one]

@[simp] theorem unitConjugate_one (e : R) : unitConjugate 1 e = e := by
  simp [unitConjugate]

end Algebra

section Banach

variable {R : Type*} [NormedRing R] [CompleteSpace R]

theorem isUnit_one_add_of_norm_lt_one (x : R) (hx : ‖x‖ < 1) :
    IsUnit (1 + x) := by
  have hn : ‖-x‖ < 1 := by simpa only [norm_neg] using hx
  refine ⟨Units.oneSub (-x) hn, ?_⟩
  change 1 - -x = 1 + x
  rw [sub_neg_eq_add]

/-- The analytic content of the small-norm similarity step in Lemma 3.3. -/
theorem isUnit_closeIntertwiner (p e : R) (h : ‖p - e‖ < 1) (he : ‖2 * e - 1‖ ≤ 1) :
    IsUnit (closeIntertwiner p e) := by
  apply isUnit_one_add_of_norm_lt_one
  calc
    _ ≤ ‖p - e‖ * ‖2 * e - 1‖ := norm_mul_le _ _
    _ ≤ ‖p - e‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ < 1 := by simpa only [mul_one] using h

private theorem continuous_inverse_of_continuous_units {X : Type*} [TopologicalSpace X]
    (u : X → R) (huc : Continuous u) (hu : ∀ x, IsUnit (u x)) :
    Continuous (fun x => Ring.inverse (u x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v, hv⟩ := hu x
  have hv' : ContinuousAt Ring.inverse (u x) := hv ▸ NormedRing.inverse_continuousAt v
  exact hv'.comp huc.continuousAt

/-- The inverse bound from the same Neumann series, with the exact denominator. -/
theorem norm_inverse_one_add_le [NormOneClass R] (x : R) (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 + x)‖ ≤ (1 - ‖x‖)⁻¹ := by
  have hn : ‖-x‖ < 1 := by simpa only [norm_neg] using hx
  have hi : Ring.inverse (1 + x) = ∑' n : ℕ, (-x) ^ n := by
    rw [← sub_neg_eq_add, NormedRing.inverse_one_sub (-x) hn]
    rfl
  rw [hi]
  simpa only [norm_one, sub_self, zero_add, norm_neg] using tsum_geometric_le_of_norm_lt_one (-x) hn

/-- A conjugation by a unit within one of the identity cannot move a norm-one
reference idempotent by more than the stated geometric-series bound. -/
theorem norm_unitConjugate_one_add_sub_le [NormOneClass R] (x e : R) (ε : ℝ)
    (hx : ‖x‖ ≤ ε) (hε : ε < 1) (he : ‖e‖ ≤ 1) :
    ‖unitConjugate (1 + x) e - e‖ ≤ 2 * ε / (1 - ε) := by
  have hsmall := hx.trans_lt hε
  have hcomm : (1 + x) * e - e * (1 + x) = x * e - e * x := by noncomm_ring
  have hm : (1 + x) * Ring.inverse (1 + x) = 1 := by
    obtain ⟨u, hu⟩ := isUnit_one_add_of_norm_lt_one x hsmall
    rw [← hu, Ring.inverse_unit, Units.mul_inv]
  have hdiff : unitConjugate (1 + x) e - e =
      (x * e - e * x) * Ring.inverse (1 + x) := by
    rw [← hcomm, sub_mul, mul_assoc (e : R), hm, mul_one]
    rfl
  have hxe : ‖x * e‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
      (by simpa only [mul_one] using hx))
  have hex : ‖e * x‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
      (by simpa only [one_mul] using hx))
  have hcinv : ‖Ring.inverse (1 + x)‖ ≤ (1 - ε)⁻¹ :=
    (norm_inverse_one_add_le x hsmall).trans
      (inv_anti₀ (sub_pos.mpr hε) (sub_le_sub_left hx 1))
  rw [hdiff]
  calc
    _ ≤ ‖x * e - e * x‖ * ‖Ring.inverse (1 + x)‖ := norm_mul_le _ _
    _ ≤ (2 * ε) * (1 - ε)⁻¹ := by
      apply mul_le_mul ((norm_sub_le _ _).trans ?_) hcinv (norm_nonneg _)
        (by linarith only [(norm_nonneg x).trans hx])
      linarith only [hxe, hex]
    _ = _ := (div_eq_mul_inv _ _).symm

variable [NormedAlgebra ℝ R]

/-- The straightened intertwiner in (3.3), with parameter in the unit interval. -/
def straightIntertwiner (p e : R) (t : I) : R :=
  1 + ((1 : ℝ) - t.val) • ((p - e) * (2 * e - 1))

theorem straightIntertwiner_isUnit (p e : R) (h : ‖p - e‖ < 1) (he : ‖2 * e - 1‖ ≤ 1)
    (t : I) : IsUnit (straightIntertwiner p e t) := by
  apply isUnit_one_add_of_norm_lt_one
  have ht : ‖1 - t.val‖ ≤ (1 : ℝ) := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith [t.property.1]
  calc
    _ ≤ ‖1 - t.val‖ * ‖(p - e) * (2 * e - 1)‖ := norm_smul_le _ _
    _ ≤ 1 * ‖(p - e) * (2 * e - 1)‖ :=
      mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ ≤ 1 * ‖p - e‖ := by
      rw [one_mul, one_mul]
      exact (norm_mul_le _ _).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg (p - e)))
    _ < 1 := by simpa only [one_mul] using h

omit [CompleteSpace R] in
theorem continuous_straightIntertwiner (p e : R) : Continuous (straightIntertwiner p e) := by
  exact continuous_const.add
    ((continuous_const.sub continuous_subtype_val).smul continuous_const)

/-- The path of conjugate idempotents used when straightening the reduced path. -/
noncomputable def straightIdempotentPath (p e : R) : I → R :=
  fun t => unitConjugate (straightIntertwiner p e t) e

theorem continuous_straightIdempotentPath (p e : R) (h : ‖p - e‖ < 1) (he : ‖2 * e - 1‖ ≤ 1) :
    Continuous (straightIdempotentPath p e) := by
  exact ((continuous_straightIntertwiner p e).mul continuous_const).mul
    (continuous_inverse_of_continuous_units _ (continuous_straightIntertwiner p e)
      (straightIntertwiner_isUnit p e h he))

theorem straightIdempotentPath_idempotent (p e : R) (h : ‖p - e‖ < 1)
    (he : ‖2 * e - 1‖ ≤ 1) (hei : e * e = e) (t : I) :
    straightIdempotentPath p e t * straightIdempotentPath p e t =
      straightIdempotentPath p e t :=
  unitConjugate_idempotent _ _ (straightIntertwiner_isUnit p e h he t) hei

theorem straightIdempotentPath_zero (p e : R) (h : ‖p - e‖ < 1)
    (he : ‖2 * e - 1‖ ≤ 1) (hp : p * p = p) (hei : e * e = e) :
    straightIdempotentPath p e 0 = p := by
  have hzero : straightIntertwiner p e 0 = closeIntertwiner p e := by
    simp [straightIntertwiner, closeIntertwiner]
  unfold straightIdempotentPath
  rw [hzero]
  exact unitConjugate_closeIntertwiner p e hp hei (isUnit_closeIntertwiner p e h he)

omit [CompleteSpace R] in
@[simp] theorem straightIdempotentPath_one (p e : R) :
    straightIdempotentPath p e 1 = e := by
  simp [straightIdempotentPath, straightIntertwiner]

theorem norm_straightIdempotentPath_sub_le [NormOneClass R] (p e : R) (ε : ℝ)
    (hp : ‖p - e‖ ≤ ε) (hε : ε < 1) (he : ‖2 * e - 1‖ ≤ 1) (he' : ‖e‖ ≤ 1)
    (t : I) : ‖straightIdempotentPath p e t - e‖ ≤ 2 * ε / (1 - ε) := by
  apply norm_unitConjugate_one_add_sub_le _ _ ε _ hε he'
  have ht : ‖1 - t.val‖ ≤ (1 : ℝ) := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith [t.property.1]
  calc
    _ ≤ ‖1 - t.val‖ * ‖(p - e) * (2 * e - 1)‖ := norm_smul_le _ _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
      rw [one_mul]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans (by simpa only [mul_one] using hp))

/-- Interpolate the two invertible intertwiners, not the two idempotents. -/
def interpolatedIntertwiner (q : I → R) (p e : R) (x : I × I) : R :=
  1 + ((1 : ℝ) - x.1.val) • ((q x.2 - e) * (2 * e - 1)) +
    x.1.val • (((1 : ℝ) - x.2.val) • ((p - e) * (2 * e - 1)))

omit [CompleteSpace R] in
private theorem continuous_interpolatedIntertwiner (q : I → R) (hq : Continuous q) (p e : R) :
    Continuous (interpolatedIntertwiner q p e) := by
  unfold interpolatedIntertwiner
  fun_prop

private theorem isUnit_interpolatedIntertwiner (q : I → R) (p e : R)
    (hp : ‖p - e‖ < 1) (hq : ∀ t, ‖q t - e‖ < 1) (he : ‖2 * e - 1‖ ≤ 1)
    (x : I × I) : IsUnit (interpolatedIntertwiner q p e x) := by
  let a := (q x.2 - e) * (2 * e - 1)
  let b := ((1 : ℝ) - x.2.val) • ((p - e) * (2 * e - 1))
  have ha : ‖a‖ ≤ ‖q x.2 - e‖ :=
    (norm_mul_le _ _).trans (by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left he (norm_nonneg (q x.2 - e))))
  have hb : ‖b‖ ≤ ‖p - e‖ := by
    have ht : ‖1 - x.2.val‖ ≤ (1 : ℝ) := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr x.2.property.2)]
      linarith [x.2.property.1]
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact (norm_mul_le _ _).trans (by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left he (norm_nonneg (p - e))))
  have hmax : max ‖q x.2 - e‖ ‖p - e‖ < 1 := max_lt_iff.mpr ⟨hq _, hp⟩
  have hs : 0 ≤ 1 - x.1.val := sub_nonneg.mpr x.1.property.2
  have hnorm : ‖((1 : ℝ) - x.1.val) • a + x.1.val • b‖ < 1 := by
    calc
      _ ≤ ‖((1 : ℝ) - x.1.val) • a‖ + ‖x.1.val • b‖ := norm_add_le _ _
      _ ≤ (1 - x.1.val) * ‖a‖ + x.1.val * ‖b‖ := by
        simpa only [Real.norm_of_nonneg hs, Real.norm_of_nonneg x.1.property.1] using
          add_le_add (norm_smul_le ((1 : ℝ) - x.1.val) a) (norm_smul_le x.1.val b)
      _ ≤ (1 - x.1.val) * max ‖q x.2 - e‖ ‖p - e‖ +
          x.1.val * max ‖q x.2 - e‖ ‖p - e‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) hs)
          (mul_le_mul_of_nonneg_left (hb.trans (le_max_right _ _)) x.1.property.1)
      _ = max ‖q x.2 - e‖ ‖p - e‖ := by ring
      _ < 1 := hmax
  have heq : interpolatedIntertwiner q p e x =
      1 + (((1 : ℝ) - x.1.val) • a + x.1.val • b) := by
    unfold interpolatedIntertwiner
    rw [add_assoc]
  rw [heq]
  exact isUnit_one_add_of_norm_lt_one _ hnorm

/-- The relative-endpoint homotopy in (3.3) is an actual continuous homotopy
of idempotent paths, before passing to any K-theory quotient. -/
theorem exists_relative_straightening (q : I → R) (p e : R)
    (hqc : Continuous q) (hq0 : q 0 = p) (hq1 : q 1 = e)
    (hqi : ∀ t, q t * q t = q t) (hei : e * e = e)
    (hq : ∀ t, ‖q t - e‖ < 1) (he : ‖2 * e - 1‖ ≤ 1) :
    ∃ H : I × I → R, Continuous H ∧ (∀ x, H x * H x = H x) ∧
      (∀ t, H (0, t) = q t) ∧ (∀ t, H (1, t) = straightIdempotentPath p e t) ∧
      (∀ s, H (s, 0) = p) ∧ (∀ s, H (s, 1) = e) := by
  have hp : ‖p - e‖ < 1 := hq0 ▸ hq 0
  have hpi : p * p = p := hq0 ▸ hqi 0
  let U := interpolatedIntertwiner q p e
  have hUc : Continuous U := continuous_interpolatedIntertwiner q hqc p e
  have hU : ∀ x, IsUnit (U x) := isUnit_interpolatedIntertwiner q p e hp hq he
  let H : I × I → R := fun x => unitConjugate (U x) e
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hUc.mul continuous_const).mul (continuous_inverse_of_continuous_units _ hUc hU)
  · intro x
    exact unitConjugate_idempotent _ _ (hU x) hei
  · intro t
    have h₀ : U (0, t) = closeIntertwiner (q t) e := by
      simp [U, interpolatedIntertwiner, closeIntertwiner]
    change unitConjugate (U (0, t)) e = q t
    rw [h₀]
    exact unitConjugate_closeIntertwiner _ _ (hqi t) hei (isUnit_closeIntertwiner _ _ (hq t) he)
  · intro t
    have h₁ : U (1, t) = straightIntertwiner p e t := by
      simp [U, interpolatedIntertwiner, straightIntertwiner]
    change unitConjugate (U (1, t)) e = _
    rw [h₁]
    rfl
  · intro s
    have h₀ : U (s, 0) = closeIntertwiner p e := by
      simp only [U, interpolatedIntertwiner, hq0, closeIntertwiner]
      have hz : ((0 : I) : ℝ) = 0 := rfl
      rw [hz, sub_zero, one_smul, add_assoc, ← add_smul, sub_add_cancel, one_smul]
    change unitConjugate (U (s, 0)) e = p
    rw [h₀]
    exact unitConjugate_closeIntertwiner _ _ hpi hei (isUnit_closeIntertwiner _ _ hp he)
  · intro s
    have h₁ : U (s, 1) = 1 := by simp [U, interpolatedIntertwiner, hq1]
    change unitConjugate (U (s, 1)) e = e
    rw [h₁, unitConjugate_one]

end Banach

end BC4lean.SL3Z
