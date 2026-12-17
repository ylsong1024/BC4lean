import BC4lean.SL3ZUnconditionalCompletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Faithfulness of the completed unconditional comparison

The proof uses a different finite coefficient restriction for each dense
approximation. It does not assume equivalence of the two scalar norms.
-/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal
open UniformSpace

variable {G : Type*} [Group G]

/-- A regular coefficient, extended to the reduced algebra by its action on δ₁. -/
noncomputable def reducedCoefficient (g : G) (b : ReducedGroupCStar G) : ℂ :=
  (b : L2Group G →L[ℂ] L2Group G) (L2Group.delta 1) g

@[simp] theorem reducedCoefficient_finite (g : G) (a : UnconditionalFinite G) :
    reducedCoefficient g (finiteComparison a) = (ofUnconditionalFinite a).coeff g :=
  integratedRepresentation_delta_one _ _

theorem continuous_reducedCoefficient (g : G) :
    Continuous (reducedCoefficient (G := G) g) := by
  unfold reducedCoefficient
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact (lp.evalCLM ℂ (fun _ : G => ℂ) 2 g).continuous.comp
    ((ContinuousLinearMap.apply ℂ _ (L2Group.delta (1 : G))).continuous.comp continuous_subtype_val)

/-- Resample finitely many coefficients from a reduced operator into the
unconditionally normed finite group algebra. -/
noncomputable def finiteResample (s : Finset G) (b : ReducedGroupCStar G) :
    UnconditionalFinite G :=
  ∑ g ∈ s, reducedCoefficient g b • toUnconditionalFinite (GroupAlgebra.delta g)

@[simp] theorem finiteResample_zero (s : Finset G) :
    finiteResample s (0 : ReducedGroupCStar G) = 0 := by
  simp [finiteResample, reducedCoefficient]

theorem continuous_finiteResample (s : Finset G) :
    Continuous (finiteResample (G := G) s) := by
  exact continuous_finsetSum _ fun g _ =>
    (continuous_reducedCoefficient g).smul continuous_const

theorem finiteResample_finite (s : Finset G) (a : UnconditionalFinite G) [DecidableEq G] :
    finiteResample s (finiteComparison a) =
      toUnconditionalFinite (MonoidAlgebra.ofCoeff ((ofUnconditionalFinite a).coeff.filter (· ∈ s))) := by
  change (∑ g ∈ s, reducedCoefficient g (finiteComparison a) • GroupAlgebra.delta g) =
    MonoidAlgebra.ofCoeff ((ofUnconditionalFinite a).coeff.filter (· ∈ s))
  simp only [reducedCoefficient_finite, GroupAlgebra.delta, MonoidAlgebra.smul_single]
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [Finsupp.filter_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The finite resampling maps composed with comparison are uniformly contractive,
independent of the number of sampled coordinates. -/
theorem norm_finiteResample_comparison_le (s : Finset G) (x : UnconditionalCompletion G) :
    ‖finiteResample s (unconditionalComparison x)‖ ≤ ‖x‖ := by
  classical
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le
      ((continuous_finiteResample s).comp continuous_unconditionalComparison).norm continuous_norm
  | ih a =>
    rw [unconditionalComparison_coe, finiteResample_finite, Completion.norm_coe,
      norm_toUnconditionalFinite]
    exact unconditionalNorm_filter_le (· ∈ s) (ofUnconditionalFinite a)

theorem finiteResample_support (a : UnconditionalFinite G) :
    finiteResample (ofUnconditionalFinite a).coeff.support (finiteComparison a) = a := by
  classical
  unfold finiteResample
  change (∑ g ∈ (ofUnconditionalFinite a).coeff.support,
      reducedCoefficient g (finiteComparison a) • GroupAlgebra.delta g) = ofUnconditionalFinite a
  simpa only [reducedCoefficient_finite] using GroupAlgebra.delta_expansion (ofUnconditionalFinite a)

/-- The canonical reduced comparison is faithful after completion. -/
theorem unconditionalComparison_injective :
    Function.Injective (unconditionalComparison (G := G)) := by
  apply (injective_iff_map_eq_zero (unconditionalComparison (G := G))).mpr
  intro x hx
  by_contra hn
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  obtain ⟨a, ha⟩ := (Completion.denseRange_coe (α := UnconditionalFinite G)).exists_dist_lt
    x (show 0 < ‖x‖ / 3 by positivity)
  have ha' : ‖x - (a : UnconditionalCompletion G)‖ < ‖x‖ / 3 := by
    simpa only [dist_eq_norm] using ha
  have hb := norm_finiteResample_comparison_le (ofUnconditionalFinite a).coeff.support
    ((a : UnconditionalCompletion G) - x)
  rw [map_sub, hx, sub_zero, unconditionalComparison_coe, finiteResample_support] at hb
  have hc : ‖a‖ ≤ ‖x - (a : UnconditionalCompletion G)‖ := by
    rwa [norm_sub_rev] at hb
  have hd := norm_add_le (x - (a : UnconditionalCompletion G)) (a : UnconditionalCompletion G)
  rw [sub_add_cancel, Completion.norm_coe] at hd
  linarith

end BC4lean.SL3Z
