import BC4lean.SL3ZComparisonConeMap
import BC4lean.SL3ZUnconditionalSubgroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The subgroup inclusion of actual comparison cones -/

namespace BC4lean.SL3Z
open UniformSpace

private theorem coneMap_isometry_of_norm {A B A' B' : Type*}
    [NormedRing A] [Algebra ℂ A] [NormedRing A'] [Algebra ℂ A']
    [NormedRing B] [NormedAlgebra ℂ B] [NormedRing B'] [NormedAlgebra ℂ B']
    {φ : A →ₐ[ℂ] B} {ψ : A' →ₐ[ℂ] B'}
    (f : comparisonCone φ →ₙₐ[ℂ] comparisonCone ψ)
    (h : ∀ x, ‖(f x).val‖ = ‖x.val‖) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (f x).val (f y).val = dist x.val y.val
  calc
    _ = ‖(f x).val - (f y).val‖ := dist_eq_norm _ _
    _ = ‖(f (x - y)).val‖ :=
      congrArg (fun z : comparisonCone ψ => ‖z.val‖) (map_sub f x y).symm
    _ = ‖(x - y).val‖ := h _
    _ = dist x.val y.val := (dist_eq_norm _ _).symm

variable {G : Type*} [Group G]

/-- The isometric unconditional subgroup inclusion is a complex algebra map. -/
noncomputable def unconditionalSubgroupAlg (K : Subgroup G) :
    UnconditionalCompletion K →ₐ[ℂ] UnconditionalCompletion G where
  toRingHom := unconditionalSubgroup K
  commutes' z := by
    change unconditionalSubgroup K ((algebraMap ℂ (UnconditionalFinite K) z :
      UnconditionalFinite K) : UnconditionalCompletion K) =
      ((algebraMap ℂ (UnconditionalFinite G) z : UnconditionalFinite G) :
        UnconditionalCompletion G)
    rw [unconditionalSubgroup_coe]
    exact congrArg (fun a : UnconditionalFinite G => (a : UnconditionalCompletion G))
      ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype).commutes z)

/-- The reduced subgroup inclusion has the same scalar structure. -/
noncomputable def reducedSubgroupAlg (K : Subgroup G) :
    ReducedGroupCStar K →ₐ[ℂ] ReducedGroupCStar G where
  toRingHom := reducedSubgroup K
  commutes' z := calc
    _ = reducedSubgroup K (unconditionalComparisonAlg (G := ↥K) (algebraMap ℂ (UnconditionalCompletion K) z)) :=
      congrArg (reducedSubgroup K) ((unconditionalComparisonAlg (G := ↥K)).commutes z).symm
    _ = unconditionalComparisonAlg (G := G) (unconditionalSubgroupAlg K
      (algebraMap ℂ (UnconditionalCompletion K) z)) :=
      (comparison_subgroup K (algebraMap ℂ (UnconditionalCompletion K) z)).symm
    _ = _ := by rw [(unconditionalSubgroupAlg K).commutes, (unconditionalComparisonAlg (G := G)).commutes]

private theorem subgroupConeSquare (K : Subgroup G) (a : UnconditionalCompletion K) :
    reducedSubgroupAlg K (unconditionalComparisonAlg a) =
      unconditionalComparisonAlg (unconditionalSubgroupAlg K a) :=
  (comparison_subgroup K a).symm

/-- The map of actual nonunital path cones associated to the subgroup square. -/
noncomputable def subgroupConeMap (K : Subgroup G) :
    UnconditionalComparisonCone K →ₙₐ[ℂ] UnconditionalComparisonCone G :=
  comparisonConeMap (A := UnconditionalCompletion K) (B := ReducedGroupCStar K)
    (A' := UnconditionalCompletion G) (B' := ReducedGroupCStar G)
    (unconditionalComparisonAlg (G := ↥K)) (unconditionalComparisonAlg (G := G))
    (unconditionalSubgroupAlg K) (reducedSubgroupAlg K)
    (show Continuous (reducedSubgroup K) from (isometry_reducedSubgroup K).continuous)
    (subgroupConeSquare K)

@[simp] theorem subgroupConeMap_projection (K : Subgroup G) (x : UnconditionalComparisonCone K) :
    coneProjection (unconditionalComparisonAlg (G := G)) (subgroupConeMap K x) =
      unconditionalSubgroupAlg K (coneProjection (unconditionalComparisonAlg (G := ↥K)) x) := rfl

theorem norm_subgroupConeMap_val (K : Subgroup G) (x : UnconditionalComparisonCone K) :
    ‖(subgroupConeMap K x).val‖ = ‖x.val‖ :=
  norm_comparisonConeMap_val
    (unconditionalComparisonAlg (G := ↥K)) (unconditionalComparisonAlg (G := G))
    (unconditionalSubgroupAlg K) (reducedSubgroupAlg K)
    (show Continuous (reducedSubgroup K) from (isometry_reducedSubgroup K).continuous)
    (subgroupConeSquare K) (norm_unconditionalSubgroup K)
    (fun b => by
      change ‖reducedSubgroup K b‖ = ‖b‖
      simpa only [dist_eq_norm, map_zero, sub_zero] using
        (isometry_reducedSubgroup K).dist_eq b 0) x

/-- The subgroup cone map identifies its source with a closed subalgebra of
the ambient cone, not with a quotient or a K-theory summand. -/
theorem isometry_subgroupConeMap (K : Subgroup G) : Isometry (subgroupConeMap K) :=
  coneMap_isometry_of_norm (φ := unconditionalComparisonAlg (G := ↥K))
    (ψ := unconditionalComparisonAlg (G := G)) (subgroupConeMap K)
    (norm_subgroupConeMap_val K)

theorem isClosed_range_subgroupConeMap (K : Subgroup G) :
    IsClosed (Set.range (subgroupConeMap K)) :=
  (isometry_subgroupConeMap K).isClosedEmbedding.isClosed_range

end BC4lean.SL3Z
