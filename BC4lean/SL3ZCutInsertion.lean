import BC4lean.SL3ZMatrixLabelAbsorption

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Insertion of the finite label vector at a selected cut -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {X G I : Type*}

/-- The vector is copied at every selected label and vanishes elsewhere. -/
noncomputable def cutInsertVector (s : Finset X) (ξ : L2Group G) : L2Group (G × X) :=
  ∑ x ∈ s, labelVector x ξ

theorem labelSlice_cutInsertVector (s : Finset X) (ξ : L2Group G) (x : X) :
    labelSlice (cutInsertVector s ξ) x = if x ∈ s then ξ else 0 := by
  change labelSliceLinear x (∑ y ∈ s, labelVector y ξ) = _
  rw [map_sum]
  by_cases hx : x ∈ s
  · rw [if_pos hx, Finset.sum_eq_single x]
    · exact labelSlice_labelVector x ξ
    · intro y _ hy
      apply lp.ext
      funext g
      exact labelVector_apply_ne y x (Ne.symm hy) ξ g
    · exact fun h => (h hx).elim
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y hy
    apply lp.ext
    funext g
    exact labelVector_apply_ne y x (fun he => hx (he.symm ▸ hy)) ξ g

/-- The exact `√|s|` cost of choosing a finite set of labels at a cut. -/
theorem norm_cutInsertVector (s : Finset X) (ξ : L2Group G) :
    ‖cutInsertVector s ξ‖ = Real.sqrt (s.card : ℝ) * ‖ξ‖ := by
  have h : ‖cutInsertVector s ξ‖ ^ 2 = (s.card : ℝ) * ‖ξ‖ ^ 2 := by
    rw [norm_sq_labelSlice, tsum_eq_sum (s := s)]
    · calc
        _ = ∑ _x ∈ s, ‖ξ‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [labelSlice_cutInsertVector, if_pos hx]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · intro x hx
      simp only [labelSlice_cutInsertVector, if_neg hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hs : 0 ≤ (s.card : ℝ) := by positivity
  have he : ‖cutInsertVector s ξ‖ ^ 2 = (Real.sqrt (s.card : ℝ) * ‖ξ‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hs]
  have hp : 0 ≤ Real.sqrt (s.card : ℝ) * ‖ξ‖ := by positivity
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hp).mp he.le)
    ((sq_le_sq₀ hp (norm_nonneg _)).mp he.ge)

/-- The corresponding linear operation without a dimension-dependent loss
from the old matrix index. -/
noncomputable def matrixCutInsert [Fintype I] (s : Finset X) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × X)) := by
  let L : PiLp 2 (fun _ : I => L2Group G) →ₗ[ℂ] PiLp 2 (fun _ : I => L2Group (G × X)) :=
    { toFun := fun ξ => WithLp.toLp 2 (fun i => cutInsertVector s (ξ i))
      map_add' := by
        intro ξ η
        apply PiLp.ext
        intro i
        change (∑ x ∈ s, labelVector x (ξ i + η i)) =
          (∑ x ∈ s, labelVector x (ξ i)) + ∑ x ∈ s, labelVector x (η i)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        apply lp.ext
        funext p
        by_cases h : p.2 = x
        · obtain ⟨g, y⟩ := p
          change y = x at h
          subst y
          simp
        · obtain ⟨g, y⟩ := p
          simp [labelVector_apply_ne x y h]
      map_smul' := by
        intro c ξ
        apply PiLp.ext
        intro i
        change (∑ x ∈ s, labelVector x (c • ξ i)) = c • ∑ x ∈ s, labelVector x (ξ i)
        let C : L2Group (G × X) →+ L2Group (G × X) :=
          { toFun := fun η => c • η, map_zero' := smul_zero _, map_add' := smul_add _ }
        change _ = C (∑ x ∈ s, labelVector x (ξ i))
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply lp.ext
        funext p
        by_cases h : p.2 = x
        · obtain ⟨g, y⟩ := p
          change y = x at h
          subst y
          simp [lp.coeFn_smul, C]
        · obtain ⟨g, y⟩ := p
          simp [labelVector_apply_ne x y h, C] }
  refine L.mkContinuous (Real.sqrt (s.card : ℝ)) (fun ξ => ?_)
  have hh : ‖L ξ‖ ^ 2 = (Real.sqrt (s.card : ℝ) * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ (L ξ), mul_pow, PiLp.norm_sq_eq_of_L2 _ ξ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖cutInsertVector s (ξ i)‖ ^ 2 = Real.sqrt (s.card : ℝ) ^ 2 * ‖ξ i‖ ^ 2
    rw [norm_cutInsertVector, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh.le

theorem norm_matrixCutInsert_le [Fintype I] (s : Finset X) :
    ‖matrixCutInsert (G := G) (I := I) s‖ ≤ Real.sqrt (s.card : ℝ) := by
  classical
  unfold matrixCutInsert
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Removing the cut label is the adjoint of insertion and has the same bound. -/
theorem norm_matrixCutInsert_adjoint_le [Fintype I] (s : Finset X) :
    ‖(matrixCutInsert (G := G) (I := I) s).adjoint‖ ≤ Real.sqrt (s.card : ℝ) := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_matrixCutInsert_le s

end BC4lean.SL3Z
