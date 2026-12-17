import BC4lean.SL3ZPermutationAbsorption

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The scalar regular norm after absorbing the permutation labels -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal

variable {G X : Type*}

/-- Restrict an amplified vector to a single label. -/
noncomputable def labelSlice (ξ : L2Group (G × X)) (x : X) : L2Group G :=
  ⟨fun g => ξ (g, x), (L2Group.mem_iff _).mpr <|
    (L2Group.summable_norm_sq ξ).comp_injective (fun _ _ h => congrArg Prod.fst h)⟩

@[simp] theorem labelSlice_apply (ξ : L2Group (G × X)) (x : X) (g : G) :
    labelSlice ξ x g = ξ (g, x) := rfl

/-- Label restriction preserves addition and scalar multiplication. -/
noncomputable def labelSliceLinear (x : X) : L2Group (G × X) →ₗ[ℂ] L2Group G where
  toFun ξ := labelSlice ξ x
  map_add' a b := by apply lp.ext; rfl
  map_smul' c ξ := by apply lp.ext; rfl

theorem norm_sq_labelSlice (ξ : L2Group (G × X)) :
    ‖ξ‖ ^ 2 = ∑' x, ‖labelSlice ξ x‖ ^ 2 := by
  let e := Equiv.prodComm X G
  have hs : Summable (fun p : X × G => ‖ξ (e p)‖ ^ 2) :=
    e.summable_iff.mpr (L2Group.summable_norm_sq ξ)
  rw [L2Group.norm_sq, ← e.tsum_eq (fun p => ‖ξ p‖ ^ 2), hs.tsum_prod]
  simp only [L2Group.norm_sq, labelSlice_apply]
  rfl

theorem summable_norm_sq_labelSlice (ξ : L2Group (G × X)) :
    Summable (fun x => ‖labelSlice ξ x‖ ^ 2) := by
  let e := Equiv.prodComm X G
  have hs := e.summable_iff.mpr (L2Group.summable_norm_sq ξ)
  have ht := (summable_prod_of_nonneg
    (f := fun p : X × G => ‖ξ (e p)‖ ^ 2) (fun _ => sq_nonneg _)).mp hs
  simpa only [L2Group.norm_sq, labelSlice_apply, e, Equiv.prodComm_apply, Prod.swap_prod_mk] using ht.2

theorem norm_labelSlice_le (ξ : L2Group (G × X)) (x : X) :
    ‖labelSlice ξ x‖ ≤ ‖ξ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2Group.norm_sq, L2Group.norm_sq]
  exact Summable.tsum_le_tsum_of_inj (fun g : G => (g, x))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
    (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)

/-- Put a scalar vector in a single label, with zero in all other labels. -/
noncomputable def labelVector (x : X) (ξ : L2Group G) : L2Group (G × X) := by
  classical
  let F (p : G × X) : ℂ := if p.2 = x then ξ p.1 else 0
  refine ⟨F, (L2Group.mem_iff _).mpr ?_⟩
  apply (Function.Injective.summable_iff (g := fun g : G => (g, x))
    (fun _ _ h => congrArg Prod.fst h) ?_).mp
  · simpa [F, Function.comp_def] using L2Group.summable_norm_sq ξ
  · rintro ⟨g, y⟩ hy
    have hn : y ≠ x := fun h => hy ⟨g, by simp [h]⟩
    simp [F, hn]

@[simp] theorem labelVector_apply_self (x : X) (ξ : L2Group G) (g : G) :
    labelVector x ξ (g, x) = ξ g := by
  classical
  change (if x = x then ξ g else 0) = _
  simp

theorem labelVector_apply_ne (x y : X) (h : y ≠ x) (ξ : L2Group G) (g : G) :
    labelVector x ξ (g, y) = 0 := by
  classical
  change (if y = x then ξ g else 0) = _
  simp [h]

@[simp] theorem labelSlice_labelVector (x : X) (ξ : L2Group G) :
    labelSlice (labelVector x ξ) x = ξ := by
  apply lp.ext
  funext g
  simp

@[simp] theorem norm_labelVector (x : X) (ξ : L2Group G) :
    ‖labelVector x ξ‖ = ‖ξ‖ := by
  have hh : ‖labelVector x ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [L2Group.norm_sq, L2Group.norm_sq]
    have hs := Function.Injective.tsum_eq
      (f := fun p : G × X => ‖labelVector x ξ p‖ ^ 2)
      (g := fun g : G => (g, x)) (fun _ _ h => congrArg Prod.fst h) (by
        rintro ⟨g, y⟩ hy
        by_contra hn
        have h : y ≠ x := fun he => hn ⟨g, by simp [he]⟩
        exact hy (by simp [labelVector_apply_ne x y h]))
    simpa only [labelVector_apply_self] using hs.symm
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.ge)

variable [Group G]

theorem labelSlice_integrateLabelShift_flat (a : GroupAlgebra G)
    (ξ : L2Group (G × X)) (x : X) :
    labelSlice (integrateLabelShift flatLabelShift a ξ) x =
      integratedRepresentation a (labelSlice ξ x) := by
  apply lp.ext
  funext g
  simp only [labelSlice_apply, integrateLabelShift_apply, integratedRepresentation_apply]
  rfl

/-- The amplified regular convolution has the same reduced norm, as long as
there is at least one label. No finiteness assumption on labels is needed. -/
theorem norm_integrateLabelShift_flat_eq [Nonempty X] (a : GroupAlgebra G) :
    ‖integrateLabelShift (X := X) flatLabelShift a‖ = reducedNorm a := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (reducedNorm_nonneg a)
    intro ξ
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (reducedNorm_nonneg a) (norm_nonneg _))).mp
    rw [norm_sq_labelSlice, mul_pow, norm_sq_labelSlice, ← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ (summable_norm_sq_labelSlice _) ?_
    · intro x
      rw [labelSlice_integrateLabelShift_flat, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (reducedNorm_nonneg a) (norm_nonneg _))).mpr
        ((integratedRepresentation a).le_opNorm _)
    · exact (summable_norm_sq_labelSlice ξ).mul_left _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    obtain ⟨x⟩ := ‹Nonempty X›
    calc
      _ = ‖labelSlice (integrateLabelShift flatLabelShift a (labelVector x ξ)) x‖ := by
        rw [labelSlice_integrateLabelShift_flat, labelSlice_labelVector]
      _ ≤ ‖integrateLabelShift flatLabelShift a (labelVector x ξ)‖ := norm_labelSlice_le _ _
      _ ≤ ‖integrateLabelShift flatLabelShift a‖ * ‖labelVector x ξ‖ :=
        (integrateLabelShift _ a).le_opNorm _
      _ = _ := by rw [norm_labelVector]

/-- The exact scalar diagonal-label absorption norm identity. -/
theorem norm_integrateLabelShift_diagonal_eq [Nonempty X] [MulAction G X] (a : GroupAlgebra G) :
    ‖integrateLabelShift (X := X) diagonalLabelShift a‖ = reducedNorm a :=
  (norm_integrateLabelShift_diagonal a).trans (norm_integrateLabelShift_flat_eq a)

end BC4lean.SL3Z
