import BC4lean.SL3ZUnconditionalStar
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The path mapping cone of the unconditional comparison -/

namespace BC4lean.SL3Z

open scoped unitInterval

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]

/-- The usual path cone: the initial value agrees with the comparison, and
the terminal value is zero. This is a nonunital algebra. -/
def comparisonCone (φ : A →ₐ[ℂ] B) : NonUnitalSubalgebra ℂ (A × C(I, B)) where
  carrier := {x | x.2 0 = φ x.1 ∧ x.2 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx₀, hx₁⟩ ⟨hy₀, hy₁⟩
    exact ⟨by simp [hx₀, hy₀], by simp [hx₁, hy₁]⟩
  mul_mem' := by
    rintro x y ⟨hx₀, hx₁⟩ ⟨hy₀, hy₁⟩
    exact ⟨by simp [hx₀, hy₀], by simp [hx₁, hy₁]⟩
  smul_mem' := by
    rintro z x ⟨hx₀, hx₁⟩
    exact ⟨by simp [hx₀], by simp [hx₁]⟩

@[simp] theorem mem_comparisonCone (φ : A →ₐ[ℂ] B) (x : A × C(I, B)) :
    x ∈ comparisonCone φ ↔ x.2 0 = φ x.1 ∧ x.2 1 = 0 := Iff.rfl

theorem isClosed_comparisonCone (φ : A →ₐ[ℂ] B) (hφ : Continuous φ) :
    IsClosed (comparisonCone φ : Set (A × C(I, B))) := by
  change IsClosed ({x : A × C(I, B) | x.2 0 = φ x.1 ∧ x.2 1 = 0})
  exact (isClosed_eq ((continuous_eval_const 0).comp continuous_snd)
    (hφ.comp continuous_fst)).inter
      (isClosed_eq ((continuous_eval_const 1).comp continuous_snd) continuous_const)

theorem completeSpace_comparisonCone [CompleteSpace A] [CompleteSpace B]
    (φ : A →ₐ[ℂ] B) (hφ : Continuous φ) : CompleteSpace (comparisonCone φ) :=
  (isClosed_comparisonCone φ hφ).isComplete.completeSpace_coe

/-- Forget the path; this is the quotient map in the path cone extension. -/
def coneProjection (φ : A →ₐ[ℂ] B) (x : comparisonCone φ) : A := x.val.1

theorem continuous_coneProjection (φ : A →ₐ[ℂ] B) :
    Continuous (coneProjection φ) := continuous_fst.comp continuous_subtype_val

/-- The affine path gives a linear, not multiplicative, section of projection. -/
noncomputable def coneSection (φ : A →ₐ[ℂ] B) (a : A) : comparisonCone φ :=
  ⟨(a, ⟨fun t : I => (1 - (t.val : ℂ)) • φ a,
    (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).smul
      continuous_const⟩), by
    rw [mem_comparisonCone]
    constructor <;> simp⟩

/-- The section is complex-linear. It is not used as an algebra homomorphism. -/
noncomputable def coneSectionLinear (φ : A →ₐ[ℂ] B) : A →ₗ[ℂ] comparisonCone φ where
  toFun := coneSection φ
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      change (1 - (t.val : ℂ)) • φ (a + b) =
        (1 - (t.val : ℂ)) • φ a + (1 - (t.val : ℂ)) • φ b
      rw [map_add, smul_add]
  map_smul' c a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      change (1 - (t.val : ℂ)) • φ (c • a) = c • ((1 - (t.val : ℂ)) • φ a)
      rw [map_smul, smul_comm]

theorem norm_coneSection_val (φ : A →ₐ[ℂ] B) (a : A) :
    ‖(coneSection φ a).val‖ = max ‖a‖ ‖φ a‖ := by
  rw [Prod.norm_def]
  congr 1
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖(1 - (t.val : ℂ)) • φ a‖ ≤ ‖φ a‖
    have h : ‖(1 - (t.val : ℂ))‖ ≤ 1 := by
      calc
        _ = |(1 : ℝ) - t.val| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
          rfl
        _ ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)]
          linarith [t.property.1]
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  · have h := (coneSection φ a).val.2.norm_coe_le_norm (0 : I)
    simpa [coneSection] using h

@[simp] theorem coneProjection_section (φ : A →ₐ[ℂ] B) (a : A) :
    coneProjection φ (coneSection φ a) = a := rfl

theorem surjective_coneProjection (φ : A →ₐ[ℂ] B) :
    Function.Surjective (coneProjection φ) := fun a => ⟨coneSection φ a, rfl⟩

/-- A cone element projects to zero exactly when its path vanishes at both endpoints. -/
theorem coneProjection_eq_zero_iff (φ : A →ₐ[ℂ] B) (hinj : Function.Injective φ)
    (x : comparisonCone φ) :
    coneProjection φ x = 0 ↔ x.val.2 0 = 0 ∧ x.val.2 1 = 0 := by
  obtain ⟨h₀, h₁⟩ := (mem_comparisonCone φ x.val).mp x.property
  constructor
  · intro h
    exact ⟨h₀.trans (by rw [show x.val.1 = 0 from h, map_zero]), h₁⟩
  · intro h
    exact hinj (h₀.symm.trans (h.1.trans (map_zero φ).symm))

/-- Regardless of injectivity of the comparison, the map kernel is exactly
the paths vanishing at both ends, with zero first coordinate. -/
def coneKernelEquiv (φ : A →ₐ[ℂ] B) :
    {x : comparisonCone φ // coneProjection φ x = 0} ≃
      {f : C(I, B) // f 0 = 0 ∧ f 1 = 0} where
  toFun x :=
    ⟨x.val.val.2, by
      obtain ⟨h₀, h₁⟩ := (mem_comparisonCone φ x.val.val).mp x.val.property
      exact ⟨h₀.trans (by rw [show x.val.val.1 = 0 from x.property, map_zero]), h₁⟩⟩
  invFun f :=
    ⟨⟨(0, f.val), (mem_comparisonCone φ (0, f.val)).mpr
      ⟨f.property.1.trans (map_zero φ).symm, f.property.2⟩⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  right_inv f := rfl

variable {G : Type*} [Group G]

/-- The actual scalar comparison cone for a discrete group. -/
noncomputable abbrev UnconditionalComparisonCone (G : Type*) [Group G] :=
  comparisonCone (A := UnconditionalCompletion G) (B := ReducedGroupCStar G)
    (unconditionalComparisonAlg (G := G))

instance unconditionalComparisonCone_complete :
    CompleteSpace (UnconditionalComparisonCone G) :=
  completeSpace_comparisonCone _ continuous_unconditionalComparison

theorem norm_unconditionalComparisonCone_section (a : UnconditionalCompletion G) :
    ‖(coneSection (unconditionalComparisonAlg (G := G)) a).val‖ = ‖a‖ := by
  rw [norm_coneSection_val, max_eq_left]
  exact norm_unconditionalComparison_le a

end BC4lean.SL3Z
