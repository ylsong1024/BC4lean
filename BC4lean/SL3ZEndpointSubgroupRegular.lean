import BC4lean.SL3ZEndpointScalarNorm
import Mathlib.GroupTheory.Coset.Defs

import Mathlib.Tactic.Group
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Right-coset coordinates for subgroup regular operators -/

namespace BC4lean.SL3Z.Endpoint

variable {G : Type*} [Group G]

/-- Extend subgroup coefficients by zero to the ambient group. -/
noncomputable def subgroupKernel (K : Subgroup G) (f : GroupAlgebra K) : GroupAlgebra G :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain (fun k : K => (k : G)) f.coeff)

theorem absCoefficients_subgroupKernel (K : Subgroup G) (f : GroupAlgebra K) :
    absCoefficients (subgroupKernel K f) = subgroupKernel K (absCoefficients f) :=
  absCoefficients_reindex _ Subtype.val_injective f

/-- Restriction to the right coset with representative r, pulled back to K. -/
noncomputable def rightCosetRestrict (K : Subgroup G) (r : G) (ξ : L2Group G) : L2Group K := by
  refine ⟨fun k => ξ ((k : G) * r), L2Group.mem_iff _ |>.mpr ?_⟩
  exact (L2Group.summable_norm_sq ξ).comp_injective
    (fun _ _ h => Subtype.ext (mul_right_cancel h))

@[simp] theorem rightCosetRestrict_apply (K : Subgroup G) (r : G) (ξ : L2Group G) (k : K) :
    rightCosetRestrict K r ξ k = ξ ((k : G) * r) := rfl

/-- The restriction intertwines the actual regular operator of the zero-extended
kernel with the intrinsic regular operator of the subgroup, on every right coset. -/
theorem rightCosetRestrict_integrated (K : Subgroup G) (r : G) (f : GroupAlgebra K)
    (ξ : L2Group G) :
    rightCosetRestrict K r (integratedRepresentation (subgroupKernel K f) ξ) =
      integratedRepresentation f (rightCosetRestrict K r ξ) := by
  apply lp.ext
  funext k
  simp only [rightCosetRestrict_apply, integratedRepresentation_apply]
  change (Finsupp.mapDomain (fun h : K => (h : G)) f.coeff).sum
      (fun g z => z * ξ (g⁻¹ * ((k : G) * r))) =
    f.coeff.sum (fun h z => z * ξ (((h⁻¹ * k : K) : G) * r))
  rw [Finsupp.sum_mapDomain_index_inj (f := fun h : K => (h : G)) Subtype.val_injective]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

/-- The index set for copies of the subgroup regular representation. -/
abbrev RightClasses (K : Subgroup G) := Quotient (QuotientGroup.rightRel K)

private theorem mk_right_translate (K : Subgroup G) (c : RightClasses K) (k : K) :
    (Quotient.mk (QuotientGroup.rightRel K) ((k : G) * c.out)) = c := by
  refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq c)
  apply QuotientGroup.rightRel_apply.mpr
  have h : c.out * ((k : G) * c.out)⁻¹ = (k : G)⁻¹ := by group
  rw [h]
  exact K.inv_mem k.property

/-- Choose one representative of each right coset. The coordinate map
`(c,k) ↦ k * c.out` is a bijection, without a normality or finite-index assumption. -/
noncomputable def rightCosetCoordinates (K : Subgroup G) : RightClasses K × K ≃ G :=
  Equiv.ofBijective (fun v => (v.2 : G) * v.1.out) <| by
    constructor
    · rintro ⟨c, k⟩ ⟨d, h⟩ eq
      have cd : c = d := by
        simpa only [mk_right_translate] using congrArg (Quotient.mk (QuotientGroup.rightRel K)) eq
      subst d
      congr 1
      exact Subtype.ext (mul_right_cancel eq)
    · intro g
      let c : RightClasses K := Quotient.mk (QuotientGroup.rightRel K) g
      have hc : g * c.out⁻¹ ∈ K := by
        apply QuotientGroup.rightRel_apply.mp
        exact Quotient.exact (Quotient.out_eq c)
      exact ⟨(c, ⟨g * c.out⁻¹, hc⟩), by change (g * c.out⁻¹) * c.out = g; group⟩

@[simp] theorem rightCosetCoordinates_apply (K : Subgroup G) (c : RightClasses K) (k : K) :
    rightCosetCoordinates K (c, k) = (k : G) * c.out := rfl

/-- The squared norm splits as the sum of the squared norms of the right fibres. -/
theorem norm_sq_rightCosetRestrict (K : Subgroup G) (ξ : L2Group G) :
    ‖ξ‖ ^ (2 : ℕ) = ∑' c : RightClasses K, ‖rightCosetRestrict K c.out ξ‖ ^ (2 : ℕ) := by
  let e := rightCosetCoordinates K
  have hs : Summable (fun c : RightClasses K × K => ‖ξ (e c)‖ ^ (2 : ℕ)) :=
    e.summable_iff.mpr (L2Group.summable_norm_sq ξ)
  rw [L2Group.norm_sq, ← e.tsum_eq (fun g => ‖ξ g‖ ^ (2 : ℕ)), hs.tsum_prod]
  simp only [L2Group.norm_sq, rightCosetRestrict_apply]
  rfl

private theorem summable_norm_sq_rightCosetRestrict (K : Subgroup G) (ξ : L2Group G) :
    Summable (fun c : RightClasses K => ‖rightCosetRestrict K c.out ξ‖ ^ (2 : ℕ)) := by
  let e := rightCosetCoordinates K
  have hs := e.summable_iff.mpr (L2Group.summable_norm_sq ξ)
  have ht := (summable_prod_of_nonneg
    (f := fun p => ‖ξ (e p)‖ ^ (2 : ℕ)) (fun _ => sq_nonneg _)).mp hs
  simpa only [L2Group.norm_sq, rightCosetRestrict_apply, e, rightCosetCoordinates_apply] using ht.2

/-- The ambient reduced norm of a zero-extended subgroup kernel is bounded above
by the intrinsic reduced norm. -/
theorem reducedNorm_subgroupKernel_le (K : Subgroup G) (f : GroupAlgebra K) :
    reducedNorm (subgroupKernel K f) ≤ reducedNorm f := by
  apply ContinuousLinearMap.opNorm_le_bound _ (reducedNorm_nonneg f)
  intro ξ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (reducedNorm_nonneg f) (norm_nonneg _))).mp
  rw [norm_sq_rightCosetRestrict K, mul_pow, norm_sq_rightCosetRestrict K, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (summable_norm_sq_rightCosetRestrict K _) ?_
  · intro c
    rw [rightCosetRestrict_integrated K, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (reducedNorm_nonneg f) (norm_nonneg _))).mpr
      ((integratedRepresentation f).le_opNorm _)
  · exact (summable_norm_sq_rightCosetRestrict K ξ).mul_left _

theorem norm_rightCosetRestrict_le (K : Subgroup G) (r : G) (ξ : L2Group G) :
    ‖rightCosetRestrict K r ξ‖ ≤ ‖ξ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2Group.norm_sq, L2Group.norm_sq]
  exact Summable.tsum_le_tsum_of_inj (fun k : K => (k : G) * r)
    (fun _ _ h => Subtype.ext (mul_right_cancel h)) (fun _ _ => sq_nonneg _)
    (fun k => by rw [rightCosetRestrict_apply])
    (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)

/-- Zero extension of a subgroup vector. -/
noncomputable def subgroupVector (K : Subgroup G) (ξ : L2Group K) : L2Group G := by
  classical
  let F (g : G) : ℂ := if h : g ∈ K then ξ ⟨g, h⟩ else 0
  refine ⟨F, (L2Group.mem_iff _).mpr ?_⟩
  apply (Function.Injective.summable_iff (g := fun k : K => (k : G)) Subtype.val_injective ?_).mp
  · simpa [F, Function.comp_def] using L2Group.summable_norm_sq ξ
  · intro g hg
    have hn : g ∉ K := fun h => hg ⟨⟨g, h⟩, rfl⟩
    simp [F, hn]

@[simp] theorem subgroupVector_apply (K : Subgroup G) (ξ : L2Group K) (k : K) :
    subgroupVector K ξ (k : G) = ξ k := by
  classical
  change (if h : (k : G) ∈ K then ξ ⟨(k : G), h⟩ else 0) = _
  simp only [dif_pos k.property]

@[simp] theorem subgroupVector_of_notMem (K : Subgroup G) (ξ : L2Group K) {g : G} (hg : g ∉ K) :
    subgroupVector K ξ g = 0 := by
  classical
  change (if h : g ∈ K then ξ ⟨g, h⟩ else 0) = _
  exact dif_neg hg

@[simp] theorem norm_subgroupVector (K : Subgroup G) (ξ : L2Group K) :
    ‖subgroupVector K ξ‖ = ‖ξ‖ := by
  apply le_antisymm
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [L2Group.norm_sq, L2Group.norm_sq]
  · have ht := Function.Injective.tsum_eq
      (f := fun g : G => ‖subgroupVector K ξ g‖ ^ (2 : ℕ))
      (g := fun k : K => (k : G)) Subtype.val_injective (by
        intro g hg
        by_contra hn
        exact hg (by simp [subgroupVector_of_notMem K ξ (fun h => hn ⟨⟨g, h⟩, rfl⟩)]))
    simpa only [subgroupVector_apply] using ht.symm.le
  · exact Summable.tsum_le_tsum_of_inj (fun k : K => (k : G)) Subtype.val_injective
      (fun _ _ => sq_nonneg _) (fun k => by rw [subgroupVector_apply])
      (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)

@[simp] theorem rightCosetRestrict_subgroupVector (K : Subgroup G) (ξ : L2Group K) :
    rightCosetRestrict K 1 (subgroupVector K ξ) = ξ := by
  apply lp.ext
  funext k
  simp only [rightCosetRestrict_apply, mul_one, subgroupVector_apply]

/-- Zero extension is isometric for the actual reduced norms. -/
theorem reducedNorm_subgroupKernel (K : Subgroup G) (f : GroupAlgebra K) :
    reducedNorm (subgroupKernel K f) = reducedNorm f := by
  apply le_antisymm (reducedNorm_subgroupKernel_le K f)
  apply ContinuousLinearMap.opNorm_le_bound _ (reducedNorm_nonneg _)
  intro ξ
  calc
    ‖integratedRepresentation f ξ‖ =
        ‖rightCosetRestrict K 1 (integratedRepresentation (subgroupKernel K f) (subgroupVector K ξ))‖ := by
      rw [rightCosetRestrict_integrated, rightCosetRestrict_subgroupVector]
    _ ≤ ‖integratedRepresentation (subgroupKernel K f) (subgroupVector K ξ)‖ :=
      norm_rightCosetRestrict_le _ _ _
    _ ≤ reducedNorm (subgroupKernel K f) * ‖subgroupVector K ξ‖ :=
      (integratedRepresentation _).le_opNorm _
    _ = _ := by rw [norm_subgroupVector]

/-- Zero extension also preserves the scalar unconditional norm. -/
theorem unconditionalScalarNorm_subgroupKernel (K : Subgroup G) (f : GroupAlgebra K) :
    unconditionalScalarNorm (subgroupKernel K f) = unconditionalScalarNorm f := by
  unfold unconditionalScalarNorm
  rw [absCoefficients_subgroupKernel, reducedNorm_subgroupKernel]

end BC4lean.SL3Z.Endpoint
