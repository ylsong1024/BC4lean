import BC4lean.SL3ZEndpointSubgroupRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Diagonal-label absorption for discrete square-summable functions -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal

variable {G X Y : Type*}

/-- Reindex an `ℓ²` vector by a bijection. -/
noncomputable def reindexL2Vector (e : X ≃ Y) (ξ : L2Group X) : L2Group Y :=
  ⟨fun y => ξ (e.symm y), (L2Group.mem_iff _).mpr
    (e.symm.summable_iff.mpr (L2Group.summable_norm_sq ξ))⟩

@[simp] theorem reindexL2Vector_apply (e : X ≃ Y) (ξ : L2Group X) (y : Y) :
    reindexL2Vector e ξ y = ξ (e.symm y) := rfl

@[simp] theorem norm_reindexL2Vector (e : X ≃ Y) (ξ : L2Group X) :
    ‖reindexL2Vector e ξ‖ = ‖ξ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp |> fun h => le_antisymm (h ?_) ?_
  · rw [L2Group.norm_sq, L2Group.norm_sq]
    exact (e.symm.tsum_eq (fun x => ‖ξ x‖ ^ 2)).le
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [L2Group.norm_sq, L2Group.norm_sq]
    exact (e.symm.tsum_eq (fun x => ‖ξ x‖ ^ 2)).ge

/-- The norm-preserving reindexing is a complex unitary equivalence. -/
noncomputable def reindexL2 (e : X ≃ Y) : L2Group X ≃ₗᵢ[ℂ] L2Group Y where
  toFun := reindexL2Vector e
  invFun := reindexL2Vector e.symm
  left_inv ξ := by apply lp.ext; funext x; simp
  right_inv ξ := by apply lp.ext; funext y; simp
  map_add' ξ η := by apply lp.ext; rfl
  map_smul' c ξ := by apply lp.ext; rfl
  norm_map' := norm_reindexL2Vector e

@[simp] theorem reindexL2_apply (e : X ≃ Y) (ξ : L2Group X) (y : Y) :
    reindexL2 e ξ y = ξ (e.symm y) := rfl

variable [Group G]

/-- Translate the group coordinate and leave the auxiliary label fixed. -/
def flatLabelShift (g : G) : G × X ≃ G × X :=
  (Equiv.mulLeft g).prodCongr (Equiv.refl X)

section Action

variable [MulAction G X]

/-- Translate the group coordinate and act on the auxiliary label. -/
def diagonalLabelShift (g : G) : G × X ≃ G × X where
  toFun p := (g * p.1, g • p.2)
  invFun p := (g⁻¹ * p.1, g⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Above group coordinate `u`, relabel by its permutation of the label set. -/
def labelAbsorptionCoords : G × X ≃ G × X where
  toFun p := (p.1, p.1 • p.2)
  invFun p := (p.1, p.1⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem labelAbsorptionCoords_intertwines (g : G) (p : G × X) :
    labelAbsorptionCoords (flatLabelShift g p) =
      diagonalLabelShift g (labelAbsorptionCoords p) := by
  exact Prod.ext rfl (mul_smul g p.1 p.2)

/-- The precise reindexing that absorbs the added permutation action at a cut. -/
theorem reindexL2_absorbs_labelShift (g : G) (ξ : L2Group (G × X)) :
    reindexL2 labelAbsorptionCoords (reindexL2 (flatLabelShift g) ξ) =
      reindexL2 (diagonalLabelShift g) (reindexL2 labelAbsorptionCoords ξ) := by
  apply lp.ext
  funext p
  simp only [reindexL2_apply]
  apply congrArg (fun z : G × X => ξ z)
  apply (flatLabelShift (X := X) g).injective
  apply labelAbsorptionCoords.injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, labelAbsorptionCoords_intertwines,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Action

/-- The finite integrated operator for an arbitrary family of permutations. -/
noncomputable def integrateLabelShift (S : G → (G × X ≃ G × X)) (a : GroupAlgebra G) :
    L2Group (G × X) →L[ℂ] L2Group (G × X) :=
  ∑ g ∈ a.coeff.support, (a.coeff g) •
    (reindexL2 (S g)).toContinuousLinearEquiv.toContinuousLinearMap

omit [Group G] in
theorem integrateLabelShift_apply (S : G → (G × X ≃ G × X))
    (a : GroupAlgebra G) (ξ : L2Group (G × X)) (p : G × X) :
    integrateLabelShift S a ξ p = ∑ g ∈ a.coeff.support, (a.coeff g) * ξ ((S g).symm p) := by
  simp only [integrateLabelShift, sum_apply, smul_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Unitarly conjugate the whole finite integrated operator, not just its letters. -/
theorem integrateLabelShift_intertwines [MulAction G X] (a : GroupAlgebra G)
    (ξ : L2Group (G × X)) :
    reindexL2 labelAbsorptionCoords (integrateLabelShift flatLabelShift a ξ) =
      integrateLabelShift diagonalLabelShift a (reindexL2 labelAbsorptionCoords ξ) := by
  simp only [integrateLabelShift, sum_apply, smul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact congrArg ((a.coeff g) • ·) (reindexL2_absorbs_labelShift g ξ)

theorem norm_integrateLabelShift_diagonal [MulAction G X] (a : GroupAlgebra G) :
    ‖integrateLabelShift (X := X) diagonalLabelShift a‖ =
      ‖integrateLabelShift (X := X) flatLabelShift a‖ := by
  let U : L2Group (G × X) ≃ₗᵢ[ℂ] L2Group (G × X) := reindexL2 labelAbsorptionCoords
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    obtain ⟨η, rfl⟩ := U.surjective ξ
    rw [← integrateLabelShift_intertwines, U.norm_map, U.norm_map]
    exact (integrateLabelShift flatLabelShift a).le_opNorm η
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    calc
      _ = ‖U (integrateLabelShift flatLabelShift a ξ)‖ := (U.norm_map _).symm
      _ = ‖integrateLabelShift diagonalLabelShift a (U ξ)‖ :=
        congrArg norm (integrateLabelShift_intertwines a ξ)
      _ ≤ ‖integrateLabelShift diagonalLabelShift a‖ * ‖U ξ‖ := (integrateLabelShift _ a).le_opNorm _
      _ = _ := by rw [U.norm_map]

end BC4lean.SL3Z
