import BC4lean.SL3ZEndpointScalarNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Domination by a positive finite convolution kernel -/

namespace BC4lean.SL3Z

open scoped BigOperators

variable {G : Type*}

/-- Pointwise modulus interpreted as a vector in the same complex Hilbert space. -/
noncomputable def vectorModulus (ξ : L2Group G) : L2Group G :=
  ⟨fun x => (‖ξ x‖ : ℂ), (L2Group.mem_iff _).mpr <| by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      L2Group.summable_norm_sq ξ⟩

@[simp] theorem vectorModulus_apply (ξ : L2Group G) (x : G) :
    vectorModulus ξ x = (‖ξ x‖ : ℂ) := rfl

@[simp] theorem norm_vectorModulus (ξ : L2Group G) : ‖vectorModulus ξ‖ = ‖ξ‖ := by
  have h : ‖vectorModulus ξ‖ ^ (2 : ℕ) = ‖ξ‖ ^ (2 : ℕ) := by
    simp only [L2Group.norm_sq, vectorModulus_apply, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

/-- Interpret a real finite kernel inside the complex group algebra. -/
noncomputable def realKernel (p : G →₀ ℝ) : GroupAlgebra G :=
  MonoidAlgebra.ofCoeff (p.mapRange (fun x : ℝ => (x : ℂ)) (by simp))

@[simp] theorem coeff_realKernel (p : G →₀ ℝ) (g : G) :
    (realKernel p).coeff g = (p g : ℂ) := rfl

theorem support_realKernel (p : G →₀ ℝ) : (realKernel p).coeff.support = p.support :=
  Finsupp.support_mapRange_of_injective Complex.ofReal_zero _ Complex.ofReal_injective

variable [Group G]

/-- Domination of complex coefficients by a nonnegative real kernel yields
pointwise domination after convolution against the modulus of a vector. -/
theorem norm_regular_apply_le_of_coeff_le (a : GroupAlgebra G) (p : G →₀ ℝ)
    (hp : ∀ g, ‖a.coeff g‖ ≤ p g) (ξ : L2Group G) (x : G) :
    ‖integratedRepresentation a ξ x‖ ≤
      ‖integratedRepresentation (realKernel p) (vectorModulus ξ) x‖ := by
  classical
  have hp0 (g : G) : 0 ≤ p g := (norm_nonneg _).trans (hp g)
  have hs : a.coeff.support ⊆ p.support := by
    intro g hg
    rw [Finsupp.mem_support_iff] at hg ⊢
    intro h
    exact hg (norm_eq_zero.mp <| le_antisymm ((hp g).trans_eq h) (norm_nonneg _))
  rw [integratedRepresentation_apply, integratedRepresentation_apply, support_realKernel]
  simp only [coeff_realKernel, vectorModulus_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun g _ =>
      mul_nonneg (hp0 g) (norm_nonneg _))]
  calc
    _ ≤ ∑ g ∈ a.coeff.support, ‖a.coeff g * ξ (g⁻¹ * x)‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ a.coeff.support, p g * ‖ξ (g⁻¹ * x)‖ :=
      Finset.sum_le_sum fun g _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hp g) (norm_nonneg _)
    _ ≤ ∑ g ∈ p.support, p g * ‖ξ (g⁻¹ * x)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun g _ _ => mul_nonneg (hp0 g) (norm_nonneg _)

/-- Domination by a positive convolution kernel bounds the actual reduced
operator norm, without using a coefficient ℓ¹ estimate. -/
theorem reducedNorm_le_of_coeff_le (a : GroupAlgebra G) (p : G →₀ ℝ)
    (hp : ∀ g, ‖a.coeff g‖ ≤ p g) : reducedNorm a ≤ reducedNorm (realKernel p) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (reducedNorm_nonneg _)
  intro ξ
  calc
    ‖integratedRepresentation a ξ‖ ≤
        ‖integratedRepresentation (realKernel p) (vectorModulus ξ)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [L2Group.norm_sq, L2Group.norm_sq]
      exact Summable.tsum_le_tsum (fun x =>
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (norm_regular_apply_le_of_coeff_le a p hp ξ x))
        (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)
    _ ≤ reducedNorm (realKernel p) * ‖vectorModulus ξ‖ :=
      (integratedRepresentation _).le_opNorm _
    _ = _ := by simp

/-- In particular, the canonical map to the reduced group algebra is
contractive on finite kernels for the scalar unconditional norm. -/
theorem reducedNorm_le_unconditionalScalarNorm (a : GroupAlgebra G) :
    reducedNorm a ≤ Endpoint.unconditionalScalarNorm a := by
  let p : G →₀ ℝ := a.coeff.mapRange (fun z : ℂ => ‖z‖) norm_zero
  have he : realKernel p = Endpoint.absCoefficients a := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp [p]
  unfold Endpoint.unconditionalScalarNorm
  rw [← he]
  exact reducedNorm_le_of_coeff_le a p (fun _ => le_rfl)

/-- Monotonicity of the reduced operator norm for nonnegative real kernels. -/
theorem reducedNorm_realKernel_mono {p q : G →₀ ℝ}
    (hp : ∀ g, 0 ≤ p g) (hpq : ∀ g, p g ≤ q g) :
    reducedNorm (realKernel p) ≤ reducedNorm (realKernel q) := by
  apply reducedNorm_le_of_coeff_le
  intro g
  simpa only [coeff_realKernel, Complex.norm_real, Real.norm_of_nonneg (hp g)] using hpq g

end BC4lean.SL3Z
