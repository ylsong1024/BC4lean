import BC4lean.SL3ZPositiveKernel
import Mathlib.Analysis.Normed.Ring.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Norm laws on the dense unconditional group algebra -/

namespace BC4lean.SL3Z
open scoped BigOperators
open Endpoint

variable {G : Type*}

/-- The real, nonnegative absolute-value coefficients of a complex kernel. -/
noncomputable def absWeight (a : GroupAlgebra G) : G →₀ ℝ :=
  a.coeff.mapRange (fun z : ℂ => ‖z‖) norm_zero

@[simp] theorem absWeight_apply (a : GroupAlgebra G) (g : G) :
    absWeight a g = ‖a.coeff g‖ := rfl

@[simp] theorem support_absWeight (a : GroupAlgebra G) :
    (absWeight a).support = a.coeff.support := by
  ext g
  simp only [Finsupp.mem_support_iff, absWeight_apply, norm_ne_zero_iff]

theorem realKernel_absWeight (a : GroupAlgebra G) :
    realKernel (absWeight a) = absCoefficients a := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp

variable [Group G]

/-- Real coefficient embedding preserves the finite group-algebra ring operations. -/
noncomputable def realKernelHom : MonoidAlgebra ℝ G →+* GroupAlgebra G :=
  MonoidAlgebra.mapRingHom G Complex.ofRealHom

@[simp] theorem realKernelHom_ofCoeff (p : G →₀ ℝ) :
    realKernelHom (MonoidAlgebra.ofCoeff p) = realKernel p := rfl

/-- Coefficientwise convolution of two real kernels. -/
noncomputable def realConvolve (p q : G →₀ ℝ) : G →₀ ℝ :=
  (MonoidAlgebra.ofCoeff p * MonoidAlgebra.ofCoeff q).coeff

theorem realKernel_realConvolve (p q : G →₀ ℝ) :
    realKernel (realConvolve p q) = realKernel p * realKernel q := by
  rw [← realKernelHom_ofCoeff, realConvolve, MonoidAlgebra.ofCoeff_coeff, map_mul]
  simp only [realKernelHom_ofCoeff]

/-- Absolute values of the product coefficients are bounded by the convolution
of the absolute values, without a finite-index assumption on the group. -/
theorem absWeight_mul_le (a b : GroupAlgebra G) (g : G) :
    absWeight (a * b) g ≤ realConvolve (absWeight a) (absWeight b) g := by
  classical
  simp only [absWeight_apply, realConvolve, MonoidAlgebra.coeff_mul,
    Finsupp.sum, support_absWeight]
  calc
    _ ≤ ∑ u ∈ a.coeff.support,
        ‖∑ v ∈ b.coeff.support, if u * v = g then a.coeff u * b.coeff v else 0‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      by_cases h : u * v = g <;> simp [h]

@[simp] theorem unconditionalScalarNorm_zero :
    unconditionalScalarNorm (0 : GroupAlgebra G) = 0 := by
  have h : absCoefficients (0 : GroupAlgebra G) = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp
  simp [unconditionalScalarNorm, h, reducedNorm]

@[simp] theorem unconditionalScalarNorm_eq_zero (a : GroupAlgebra G) :
    unconditionalScalarNorm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact (reducedNorm_eq_zero _).mp <| le_antisymm
      ((reducedNorm_le_unconditionalScalarNorm a).trans_eq h) (reducedNorm_nonneg a)
  · rintro rfl
    exact unconditionalScalarNorm_zero

theorem unconditionalScalarNorm_add_le (a b : GroupAlgebra G) :
    unconditionalScalarNorm (a + b) ≤ unconditionalScalarNorm a + unconditionalScalarNorm b := by
  have h : realKernel (absWeight a + absWeight b) = absCoefficients a + absCoefficients b := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp
  unfold unconditionalScalarNorm
  rw [← realKernel_absWeight]
  refine (reducedNorm_realKernel_mono (fun g => by rw [absWeight_apply]; exact norm_nonneg _) (q := absWeight a + absWeight b) ?_).trans ?_
  · intro g
    simpa only [absWeight_apply, Finsupp.add_apply, MonoidAlgebra.coeff_add] using
      norm_add_le (a.coeff g) (b.coeff g)
  · rw [h]
    exact reducedNorm_add_le _ _

theorem unconditionalScalarNorm_mul_le (a b : GroupAlgebra G) :
    unconditionalScalarNorm (a * b) ≤ unconditionalScalarNorm a * unconditionalScalarNorm b := by
  unfold unconditionalScalarNorm
  rw [← realKernel_absWeight]
  refine (reducedNorm_realKernel_mono (fun g => by rw [absWeight_apply]; exact norm_nonneg _) (absWeight_mul_le a b)).trans ?_
  rw [realKernel_realConvolve, realKernel_absWeight, realKernel_absWeight]
  exact reducedNorm_mul_le _ _

@[simp] theorem unconditionalScalarNorm_smul (z : ℂ) (a : GroupAlgebra G) :
    unconditionalScalarNorm (z • a) = ‖z‖ * unconditionalScalarNorm a := by
  have h : absCoefficients (z • a) = (‖z‖ : ℂ) • absCoefficients a := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp
  unfold unconditionalScalarNorm
  rw [h, reducedNorm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

@[simp] theorem unconditionalScalarNorm_star (a : GroupAlgebra G) :
    unconditionalScalarNorm (star a) = unconditionalScalarNorm a := by
  have h : absCoefficients (star a) = star (absCoefficients a) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp [GroupAlgebra.coeff_star]
  simp only [unconditionalScalarNorm, h, reducedNorm_star]

end BC4lean.SL3Z
