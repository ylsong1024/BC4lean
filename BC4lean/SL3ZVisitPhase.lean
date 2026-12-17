import BC4lean.SL3ZMatrixLabelAbsorption
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Visit phases and the finite label vector at a cut -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal

variable {X : Type*}

/-- Multiplication by unimodular pointwise phases on a discrete Hilbert space. -/
noncomputable def pointwisePhaseVector (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1)
    (ξ : L2Group X) : L2Group X :=
  ⟨fun x => p x * ξ x, (L2Group.mem_iff _).mpr <| by
    simp only [norm_mul, hp, one_mul]
    exact L2Group.summable_norm_sq ξ⟩

@[simp] theorem pointwisePhaseVector_apply (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1)
    (ξ : L2Group X) (x : X) : pointwisePhaseVector p hp ξ x = p x * ξ x := rfl

theorem norm_pointwisePhaseVector (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1) (ξ : L2Group X) :
    ‖pointwisePhaseVector p hp ξ‖ = ‖ξ‖ := by
  have h : ‖pointwisePhaseVector p hp ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp only [L2Group.norm_sq, pointwisePhaseVector_apply, norm_mul, hp, one_mul]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

/-- Every visit phase is a unitary even for an infinite auxiliary label set. -/
noncomputable def pointwisePhase (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1) :
    L2Group X ≃ₗᵢ[ℂ] L2Group X where
  toFun := pointwisePhaseVector p hp
  invFun := pointwisePhaseVector (fun x => (p x)⁻¹) (fun x => by simp [norm_inv, hp])
  left_inv ξ := by
    apply lp.ext
    funext x
    have hne : p x ≠ 0 := by intro h; simpa [h] using hp x
    simp only [pointwisePhaseVector_apply, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  right_inv ξ := by
    apply lp.ext
    funext x
    have hne : p x ≠ 0 := by intro h; simpa [h] using hp x
    simp only [pointwisePhaseVector_apply, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  map_add' ξ η := by
    apply lp.ext
    funext x
    simp only [pointwisePhaseVector_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c ξ := by
    apply lp.ext
    funext x
    simp only [pointwisePhaseVector_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm]
  norm_map' := norm_pointwisePhaseVector p hp

/-- The actual indicator phase used for the visit count between cuts. -/
noncomputable def visitPhaseValue (b : X → Bool) (θ : ℝ) (x : X) : ℂ :=
  if b x then Complex.exp (θ * Complex.I) else 1

theorem norm_visitPhaseValue (b : X → Bool) (θ : ℝ) (x : X) :
    ‖visitPhaseValue b θ x‖ = 1 := by
  unfold visitPhaseValue
  split <;> simp [Complex.norm_exp_ofReal_mul_I]

/-- The phase lifted to the old finite matrix space and auxiliary label Hilbert space. -/
noncomputable def matrixVisitPhase {G I : Type*} [Fintype I] (b : X → Bool) (θ : ℝ) :
    PiLp 2 (fun _ : I => L2Group (G × X)) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : I => L2Group (G × X)) :=
  hilbertSumReindex (pointwisePhase (fun x => visitPhaseValue b θ x.2)
    (fun x => norm_visitPhaseValue b θ x.2))

/-- Inserting an arbitrary visit phase between two bounded operators cannot
increase the product-of-norms bound. -/
theorem norm_comp_matrixVisitPhase_le {G I : Type*} [Fintype I] (b : X → Bool) (θ : ℝ)
    (T U : PiLp 2 (fun _ : I => L2Group (G × X)) →L[ℂ]
      PiLp 2 (fun _ : I => L2Group (G × X))) :
    ‖T.comp ((matrixVisitPhase b θ).toContinuousLinearEquiv.toContinuousLinearMap.comp U)‖ ≤
      ‖T‖ * ‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖T (matrixVisitPhase b θ (U x))‖ ≤ (‖T‖ * ‖U‖) * ‖x‖
  calc
    _ ≤ ‖T‖ * ‖matrixVisitPhase b θ (U x)‖ := T.le_opNorm _
    _ ≤ _ := by
      rw [(matrixVisitPhase b θ).norm_map, mul_assoc]
      exact mul_le_mul_of_nonneg_left (U.le_opNorm x) (norm_nonneg _)

end BC4lean.SL3Z
