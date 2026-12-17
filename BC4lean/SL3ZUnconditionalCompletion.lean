import BC4lean.SL3ZUnconditionalRingNorm
import BC4lean.ReducedGroupCStar
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.UniformRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The scalar unconditional completion and its comparison map -/

namespace BC4lean.SL3Z

open Endpoint
open UniformSpace

variable {G : Type*} [Group G]

/-- The unconditional ring norm on the algebraic complex group algebra. -/
noncomputable def unconditionalRingNorm : RingNorm (GroupAlgebra G) where
  toFun := unconditionalScalarNorm
  map_zero' := unconditionalScalarNorm_zero
  add_le' := unconditionalScalarNorm_add_le
  mul_le' := unconditionalScalarNorm_mul_le
  neg' a := by
    simpa using unconditionalScalarNorm_smul (-1 : ℂ) a
  eq_zero_of_map_eq_zero' a := (unconditionalScalarNorm_eq_zero a).mp

/-- A type synonym so the unconditional norm does not override other norms. -/
def UnconditionalFinite (G : Type*) := GroupAlgebra G

noncomputable instance : NormedRing (UnconditionalFinite G) :=
  (unconditionalRingNorm (G := G)).toNormedRing

noncomputable instance : NormedAlgebra ℂ (UnconditionalFinite G) where
  toAlgebra := inferInstanceAs (Algebra ℂ (GroupAlgebra G))
  norm_smul_le z a := (unconditionalScalarNorm_smul z (a : GroupAlgebra G)).le

/-- The same finite kernel with its unconditional norm. -/
def toUnconditionalFinite (a : GroupAlgebra G) : UnconditionalFinite G := a

/-- Forget the norm on a finite kernel. -/
def ofUnconditionalFinite (a : UnconditionalFinite G) : GroupAlgebra G := a

@[simp] theorem norm_toUnconditionalFinite (a : GroupAlgebra G) :
    ‖toUnconditionalFinite a‖ = unconditionalScalarNorm a := rfl

/-- The metric completion for the manuscript's scalar unconditional norm. -/
abbrev UnconditionalCompletion (G : Type*) [Group G] :=
  Completion (UnconditionalFinite G)

/-- The regular representation on the dense unconditional input ring. -/
noncomputable def finiteComparison : UnconditionalFinite G →+* ReducedGroupCStar G :=
  (integratedToReduced (Γ := G)).toRingHom

theorem norm_finiteComparison_le (a : UnconditionalFinite G) :
    ‖finiteComparison a‖ ≤ ‖a‖ :=
  reducedNorm_le_unconditionalScalarNorm (ofUnconditionalFinite a)

theorem continuous_finiteComparison :
    Continuous (finiteComparison (G := G)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, map_sub] using
    norm_finiteComparison_le (a - b)

/-- Canonical comparison to the project's concrete reduced group C-star algebra. -/
noncomputable def unconditionalComparison :
    UnconditionalCompletion G →+* ReducedGroupCStar G :=
  Completion.extensionHom finiteComparison continuous_finiteComparison

@[simp] theorem unconditionalComparison_coe (a : UnconditionalFinite G) :
    unconditionalComparison (a : UnconditionalCompletion G) = finiteComparison a :=
  Completion.extensionHom_coe _ continuous_finiteComparison a

/-- The comparison is complex-linear as well as multiplicative. -/
noncomputable def unconditionalComparisonAlg :
    UnconditionalCompletion G →ₐ[ℂ] ReducedGroupCStar G where
  toRingHom := unconditionalComparison
  commutes' z := by
    change unconditionalComparison ((algebraMap ℂ (UnconditionalFinite G) z : UnconditionalFinite G) : UnconditionalCompletion G) = _
    rw [unconditionalComparison_coe]
    exact (integratedToReduced (Γ := G)).commutes z

theorem continuous_unconditionalComparison :
    Continuous (unconditionalComparison (G := G)) :=
  Completion.continuous_extension

theorem norm_unconditionalComparison_le (x : UnconditionalCompletion G) :
    ‖unconditionalComparison x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le continuous_unconditionalComparison.norm continuous_norm
  | ih a => simpa only [unconditionalComparison_coe, Completion.norm_coe] using
      norm_finiteComparison_le a

theorem denseRange_unconditionalComparison :
    DenseRange (unconditionalComparison (G := G)) := by
  apply (denseRange_integratedToReduced (Γ := G)).mono
  rintro x ⟨a, rfl⟩
  exact ⟨(toUnconditionalFinite a : UnconditionalCompletion G),
    unconditionalComparison_coe (toUnconditionalFinite a)⟩

/-- Finite restriction is contractive for the unconditional norm. -/
theorem unconditionalNorm_filter_le (p : G → Prop) [DecidablePred p] (a : GroupAlgebra G) :
    unconditionalScalarNorm (MonoidAlgebra.ofCoeff (a.coeff.filter p)) ≤
      unconditionalScalarNorm a := by
  unfold unconditionalScalarNorm
  rw [← realKernel_absWeight, ← realKernel_absWeight]
  apply reducedNorm_realKernel_mono
  · intro g
    rw [absWeight_apply]
    exact norm_nonneg _
  · intro g
    rw [absWeight_apply, absWeight_apply]
    change ‖a.coeff.filter p g‖ ≤ ‖a.coeff g‖
    by_cases h : p g <;> simp [h]

end BC4lean.SL3Z
