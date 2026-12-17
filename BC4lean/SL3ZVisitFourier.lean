import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Fourier expansion of a finite visit-count function -/

namespace BC4lean.SL3Z

open scoped BigOperators ZMod

variable {N : ℕ} [NeZero N]

/-- Fourier coefficients normalized for counting-measure inversion. -/
noncomputable def visitFourierCoeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

/-- Expansion of a count function into the unitary scalar characters of the
finite cyclic group. -/
theorem visitFourier_expansion (f : ZMod N → ℂ) (v : ZMod N) :
    f v = ∑ k : ZMod N, ZMod.stdAddChar (k * v) * visitFourierCoeff f k := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) v
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [visitFourierCoeff, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem norm_visitFourierCoeff_le (f : ZMod N → ℂ) (M : ℝ)
    (hM : ∀ v, ‖f v‖ ≤ M) (k : ZMod N) : ‖visitFourierCoeff f k‖ ≤ M := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold visitFourierCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast, ZMod.dft_apply]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ j : ZMod N, ‖ZMod.stdAddChar (-(j * k)) • f j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : ZMod N, M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have hunit : ‖ZMod.stdAddChar (-(j * k))‖ = 1 := by
        exact Circle.norm_coe (ZMod.toCircle _)
      rw [norm_smul, hunit, one_mul]
      exact hM j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-- The Fourier coefficient absolute values cost at most the number of residues
times the uniform bound, as used before the telescoping estimate in Section 5. -/
theorem sum_norm_visitFourierCoeff_le (f : ZMod N → ℂ) (M : ℝ)
    (hM : ∀ v, ‖f v‖ ≤ M) :
    ∑ k : ZMod N, ‖visitFourierCoeff f k‖ ≤ (N : ℝ) * M := by
  calc
    _ ≤ ∑ _k : ZMod N, M := Finset.sum_le_sum fun k _ => norm_visitFourierCoeff_le f M hM k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Bounding a Fourier-assembled phase sum costs at most (N M) times a
uniform bound on the phase operators. -/
theorem norm_visitFourier_phaseSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ZMod N → ℂ) (M L : ℝ) (hM : ∀ v, ‖f v‖ ≤ M) (hL : 0 ≤ L)
    (T : ZMod N → E) (hT : ∀ k, ‖T k‖ ≤ L) :
    ‖∑ k : ZMod N, visitFourierCoeff f k • T k‖ ≤ ((N : ℝ) * M) * L := by
  calc
    _ ≤ ∑ k : ZMod N, ‖visitFourierCoeff f k • T k‖ := norm_sum_le _ _
    _ ≤ ∑ k : ZMod N, ‖visitFourierCoeff f k‖ * L := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hT k) (norm_nonneg _)
    _ = (∑ k : ZMod N, ‖visitFourierCoeff f k‖) * L := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_norm_visitFourierCoeff_le f M hM) hL

end BC4lean.SL3Z
