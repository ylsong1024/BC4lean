import BC4lean.IntegratedRepresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Scalar endpoint translations for the two norms

These are isometries in a fixed ambient group. This does not yet identify the
intrinsic stabilizer and ambient regular norms, or compare the paper's matrix norms.
-/

namespace BC4lean.SL3Z.Endpoint

variable {G : Type*}

/-- Take absolute values coefficientwise (interpreted as complex coefficients). -/
noncomputable def absCoefficients (f : GroupAlgebra G) : GroupAlgebra G :=
  MonoidAlgebra.ofCoeff (f.coeff.mapRange (fun z : ℂ => (‖z‖ : ℂ)) (by simp))

@[simp] theorem coeff_absCoefficients (f : GroupAlgebra G) (g : G) :
    (absCoefficients f).coeff g = (‖f.coeff g‖ : ℂ) := by
  simp [absCoefficients]

/-- Zero extension along an injective label map commutes with absolute values.
No additivity of complex absolute value is used. -/
theorem absCoefficients_reindex {H : Type*} (q : H → G)
    (hq : Function.Injective q) (f : GroupAlgebra H) :
    absCoefficients (MonoidAlgebra.ofCoeff (Finsupp.mapDomain q f.coeff)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain q (absCoefficients f).coeff) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  change (absCoefficients (MonoidAlgebra.ofCoeff (Finsupp.mapDomain q f.coeff))).coeff g =
    (Finsupp.mapDomain q (absCoefficients f).coeff) g
  rw [coeff_absCoefficients]
  change (‖(Finsupp.mapDomain q f.coeff) g‖ : ℂ) =
    (Finsupp.mapDomain q (absCoefficients f).coeff) g
  by_cases hg : g ∈ Set.range q
  · obtain ⟨h, rfl⟩ := hg
    rw [Finsupp.mapDomain_apply hq, Finsupp.mapDomain_apply hq, coeff_absCoefficients]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hg, Finsupp.mapDomain_of_notMem_range _ _ hg]
    simp

variable [Group G]

/-- The scalar norm used for the paper's unconditional completion. -/
noncomputable def unconditionalScalarNorm (f : GroupAlgebra G) : ℝ :=
  reducedNorm (absCoefficients f)

/-- Sandwich a finite kernel by two group elements; they may be different. -/
noncomputable def translateKernel (l r : G) (f : GroupAlgebra G) : GroupAlgebra G :=
  GroupAlgebra.delta l * f * GroupAlgebra.delta r

@[simp] theorem coeff_translateKernel (l r : G) (f : GroupAlgebra G) (g : G) :
    (translateKernel l r f).coeff g = f.coeff (l⁻¹ * g * r⁻¹) := by
  simp [translateKernel, GroupAlgebra.delta, mul_assoc]

@[simp] theorem translateKernel_inverse (l r : G) (f : GroupAlgebra G) :
    translateKernel l⁻¹ r⁻¹ (translateKernel l r f) = f := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [mul_assoc]

/-- Absolute values commute with independent left and right group translations. -/
theorem absCoefficients_translateKernel (l r : G) (f : GroupAlgebra G) :
    absCoefficients (translateKernel l r f) = translateKernel l r (absCoefficients f) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [coeff_absCoefficients, coeff_translateKernel]

private theorem reducedNorm_translateKernel_le (l r : G) (f : GroupAlgebra G) :
    reducedNorm (translateKernel l r f) ≤ reducedNorm f := by
  calc
    _ ≤ reducedNorm (GroupAlgebra.delta l * f) * reducedNorm (GroupAlgebra.delta r) :=
      reducedNorm_mul_le _ _
    _ = reducedNorm (GroupAlgebra.delta l * f) := by simp
    _ ≤ reducedNorm (GroupAlgebra.delta l) * reducedNorm f := reducedNorm_mul_le _ _
    _ = reducedNorm f := by simp

/-- The scalar reduced norm is invariant under independent left and right translations. -/
theorem reducedNorm_translateKernel (l r : G) (f : GroupAlgebra G) :
    reducedNorm (translateKernel l r f) = reducedNorm f := by
  apply le_antisymm (reducedNorm_translateKernel_le l r f)
  simpa only [translateKernel_inverse] using
    (reducedNorm_translateKernel_le l⁻¹ r⁻¹ (translateKernel l r f))

/-- The scalar unconditional norm has the same invariance in a fixed ambient group. -/
theorem unconditionalScalarNorm_translateKernel (l r : G) (f : GroupAlgebra G) :
    unconditionalScalarNorm (translateKernel l r f) = unconditionalScalarNorm f := by
  unfold unconditionalScalarNorm
  rw [absCoefficients_translateKernel, reducedNorm_translateKernel]

end BC4lean.SL3Z.Endpoint
