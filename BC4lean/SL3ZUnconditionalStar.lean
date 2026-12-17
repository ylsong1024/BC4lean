import BC4lean.SL3ZUnconditionalInjective
import BC4lean.SL3ZUnconditionalSubgroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The continuous involution on the scalar unconditional Banach algebra -/

namespace BC4lean.SL3Z
open UniformSpace

variable {G : Type*} [Group G]

noncomputable instance unconditionalFiniteStar : Star (UnconditionalFinite G) :=
  inferInstanceAs (Star (GroupAlgebra G))

theorem isometry_unconditionalFiniteStar :
    Isometry (star : UnconditionalFinite G → UnconditionalFinite G) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  change Endpoint.unconditionalScalarNorm (star (ofUnconditionalFinite a) -
    star (ofUnconditionalFinite b)) =
      Endpoint.unconditionalScalarNorm (ofUnconditionalFinite a - ofUnconditionalFinite b)
  rw [← star_sub, unconditionalScalarNorm_star]

/-- Extend the dense involution by continuity in the manuscript's norm. -/
noncomputable instance unconditionalCompletionStar : Star (UnconditionalCompletion G) :=
  ⟨Completion.map (star : UnconditionalFinite G → UnconditionalFinite G)⟩

@[simp] theorem unconditionalCompletion_star_coe (a : UnconditionalFinite G) :
    star (a : UnconditionalCompletion G) = (star a : UnconditionalFinite G) :=
  Completion.map_coe isometry_unconditionalFiniteStar.uniformContinuous a

instance unconditionalContinuousStar : ContinuousStar (UnconditionalCompletion G) :=
  ⟨Completion.continuous_map⟩

theorem unconditionalComparison_star (a : UnconditionalCompletion G) :
    unconditionalComparison (star a) = star (unconditionalComparison a) := by
  induction a using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_unconditionalComparison.comp continuous_star)
      (continuous_star.comp continuous_unconditionalComparison)
  | ih a =>
    rw [unconditionalCompletion_star_coe, unconditionalComparison_coe, unconditionalComparison_coe]
    exact map_star (integratedToReduced (Γ := G)) (ofUnconditionalFinite a)

noncomputable instance unconditionalCompletionStarRing : StarRing (UnconditionalCompletion G) :=
  unconditionalComparison_injective.starRing unconditionalComparison
    unconditionalComparison_star (map_add _) (map_mul _)

instance unconditionalCompletionStarModule : StarModule ℂ (UnconditionalCompletion G) :=
  Function.Injective.starModule unconditionalComparison ℂ unconditionalComparison_injective
    unconditionalComparison_star (map_smul unconditionalComparisonAlg)

instance unconditionalNormedStarGroup : NormedStarGroup (UnconditionalCompletion G) where
  norm_star_le a := by
    induction a using Completion.induction_on with
    | hp => exact isClosed_le continuous_star.norm continuous_norm
    | ih a =>
      rw [unconditionalCompletion_star_coe, Completion.norm_coe, Completion.norm_coe]
      change Endpoint.unconditionalScalarNorm (star (ofUnconditionalFinite a)) ≤
        Endpoint.unconditionalScalarNorm (ofUnconditionalFinite a)
      exact le_of_eq (unconditionalScalarNorm_star (ofUnconditionalFinite a))

/-- The faithful comparison preserves involution as well as the algebra structure. -/
noncomputable def unconditionalComparisonStarAlg :
    UnconditionalCompletion G →⋆ₐ[ℂ] ReducedGroupCStar G where
  toAlgHom := unconditionalComparisonAlg
  map_star' := unconditionalComparison_star

end BC4lean.SL3Z
