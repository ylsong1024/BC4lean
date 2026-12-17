import BC4lean.SL3ZUnconditionalCompletion
import BC4lean.SL3ZEndpointSubgroupRegular
import BC4lean.ReducedCompletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Functoriality of the unconditional completion for subgroup inclusion -/

namespace BC4lean.SL3Z
open UniformSpace

variable {G : Type*} [Group G]

/-- Zero extension on finite kernels is genuinely multiplicative. -/
noncomputable def unconditionalFiniteSubgroup (K : Subgroup G) :
    UnconditionalFinite K →+* UnconditionalFinite G :=
  MonoidAlgebra.mapDomainRingHom ℂ K.subtype

@[simp] theorem norm_unconditionalFiniteSubgroup (K : Subgroup G) (f : UnconditionalFinite K) :
    ‖unconditionalFiniteSubgroup K f‖ = ‖f‖ :=
  Endpoint.unconditionalScalarNorm_subgroupKernel K (ofUnconditionalFinite f)

theorem isometry_unconditionalFiniteSubgroup (K : Subgroup G) :
    Isometry (unconditionalFiniteSubgroup K) := by
  apply Isometry.of_dist_eq
  intro f h
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_unconditionalFiniteSubgroup]

/-- Extend the subgroup inclusion to the two completed complex normed rings. -/
noncomputable def unconditionalSubgroup (K : Subgroup G) :
    UnconditionalCompletion K →+* UnconditionalCompletion G :=
  Completion.mapRingHom (unconditionalFiniteSubgroup K)
    (isometry_unconditionalFiniteSubgroup K).continuous

@[simp] theorem unconditionalSubgroup_coe (K : Subgroup G) (f : UnconditionalFinite K) :
    unconditionalSubgroup K (f : UnconditionalCompletion K) =
      (unconditionalFiniteSubgroup K f : UnconditionalCompletion G) := by
  change Completion.map (unconditionalFiniteSubgroup K) (f : UnconditionalCompletion K) = _
  exact Completion.map_coe (isometry_unconditionalFiniteSubgroup K).uniformContinuous f

theorem continuous_unconditionalSubgroup (K : Subgroup G) :
    Continuous (unconditionalSubgroup K) := Completion.continuous_map

@[simp] theorem norm_unconditionalSubgroup (K : Subgroup G) (f : UnconditionalCompletion K) :
    ‖unconditionalSubgroup K f‖ = ‖f‖ := by
  induction f using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_unconditionalSubgroup K).norm continuous_norm
  | ih a => simp only [unconditionalSubgroup_coe, Completion.norm_coe,
      norm_unconditionalFiniteSubgroup]

theorem isometry_unconditionalSubgroup (K : Subgroup G) :
    Isometry (unconditionalSubgroup K) := by
  apply Isometry.of_dist_eq
  intro f h
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_unconditionalSubgroup]

/-- The same zero extension on the reduced-norm finite algebra. -/
noncomputable def reducedFiniteSubgroup (K : Subgroup G) :
    ReducedNormGroupAlgebra K →+* ReducedNormGroupAlgebra G :=
  MonoidAlgebra.mapDomainRingHom ℂ K.subtype

theorem isometry_reducedFiniteSubgroup (K : Subgroup G) :
    Isometry (reducedFiniteSubgroup K) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  exact Endpoint.reducedNorm_subgroupKernel K f

/-- The isometric inclusion of the concrete reduced subgroup algebra. -/
noncomputable def reducedSubgroup (K : Subgroup G) :
    ReducedGroupCStar K →+* ReducedGroupCStar G :=
  (completionMap G).comp ((isometry_reducedFiniteSubgroup K).mapRingHom.comp
    (reducedCompletionEquiv K).symm.toRingEquiv.toRingHom)

theorem isometry_reducedSubgroup (K : Subgroup G) : Isometry (reducedSubgroup K) := by
  have hi : Isometry ((reducedCompletionEquiv K).symm) := by
    intro a b
    simpa only [StarAlgEquiv.apply_symm_apply] using
      ((reducedCompletionEquiv_isometry K) ((reducedCompletionEquiv K).symm a)
        ((reducedCompletionEquiv K).symm b)).symm
  exact (completionMap_isometry G).comp
    ((isometry_reducedFiniteSubgroup K).isometry_mapRingHom.comp hi)

@[simp] theorem reducedSubgroup_integrated (K : Subgroup G) (f : GroupAlgebra K) :
    reducedSubgroup K (integratedToReduced f) = integratedToReduced (Endpoint.subgroupKernel K f) := by
  have h : (reducedCompletionEquiv K).symm (integratedToReduced f) =
      ((ReducedNormGroupAlgebra.ofGroupAlgebra K f) : ReducedCompletion K) := by
    apply (reducedCompletionEquiv K).injective
    change (reducedCompletionEquiv K) ((reducedCompletionEquiv K).symm (integratedToReduced f)) =
      (reducedCompletionEquiv K) ((ReducedNormGroupAlgebra.ofGroupAlgebra K f : ReducedNormGroupAlgebra K) :
        ReducedCompletion K)
    exact (StarAlgEquiv.apply_symm_apply _ _).trans (reducedCompletionEquiv_coe K _).symm
  change completionMap G ((isometry_reducedFiniteSubgroup K).mapRingHom
    ((reducedCompletionEquiv K).symm (integratedToReduced f))) = _
  rw [h, Isometry.mapRingHom_coe, completionMap_coe]
  rfl

/-- The subgroup inclusions commute with the unconditional comparison on the
actual completions, by comparison on the common dense finite algebra. -/
theorem comparison_subgroup (K : Subgroup G) (f : UnconditionalCompletion K) :
    unconditionalComparison (unconditionalSubgroup K f) =
      reducedSubgroup K (unconditionalComparison f) := by
  induction f using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_unconditionalComparison.comp (continuous_unconditionalSubgroup K))
      ((isometry_reducedSubgroup K).continuous.comp continuous_unconditionalComparison)
  | ih a =>
    rw [unconditionalSubgroup_coe, unconditionalComparison_coe, unconditionalComparison_coe]
    exact (reducedSubgroup_integrated K (ofUnconditionalFinite a)).symm

end BC4lean.SL3Z
