import BC4lean.SL3ZEndpointFinite
import BC4lean.SL3ZEndpointSubgroupRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Intrinsic and ambient norms of individual endpoint entries -/

namespace BC4lean.SL3Z.Endpoint

variable {G X : Type*} [Group G] [MulAction G X]

/-- The group-algebra sandwich is the literal pushforward of coefficients
by multiplication on the left and on the right. -/
theorem translateKernel_eq_reindex (l r : G) (f : GroupAlgebra G) :
    translateKernel l r f =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain (fun g => l * g * r) f.coeff) := by
  let t : G → G := fun g => l * g * r
  have hi : Function.Injective t := fun _ _ h => mul_left_cancel (mul_right_cancel h)
  have hs : Function.Surjective t := fun g => ⟨l⁻¹ * g * r⁻¹, by dsimp [t]; group⟩
  apply MonoidAlgebra.coeff_injective
  ext g
  obtain ⟨h, rfl⟩ := hs g
  change (translateKernel l r f).coeff (t h) = (Finsupp.mapDomain t f.coeff) (t h)
  rw [Finsupp.mapDomain_apply hi, coeff_translateKernel]
  congr 1
  dsimp [t]
  group

/-- An ambient endpoint entry is the stabilizer entry, zero extended and
then translated by the two orbit representatives. -/
theorem entry_eq_translate_subgroup {o D E : X}
    (aD : Transporter (G := G) D o) (aE : Transporter (G := G) E o)
    (f : Transporter (G := G) D E →₀ ℂ) :
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val f) =
      translateKernel aD.val aE.val⁻¹
        (subgroupKernel (MulAction.stabilizer G o) (entryCoords aD aE f)) := by
  rw [translateKernel_eq_reindex]
  simp only [subgroupKernel, entryCoords, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, MonoidAlgebra.coeffAddEquiv_symm_apply,
    MonoidAlgebra.coeff_ofCoeff, ← Finsupp.mapDomain_comp]
  apply congrArg (fun q : Transporter (G := G) D E → G =>
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain q f))
  funext g
  change g.val = aD.val * (aD.val⁻¹ * g.val * aE.val) * aE.val⁻¹
  group

/-- The reduced entry norm is exactly its intrinsic stabilizer norm. -/
theorem reducedNorm_endpointEntry {o D E : X}
    (aD : Transporter (G := G) D o) (aE : Transporter (G := G) E o)
    (f : Transporter (G := G) D E →₀ ℂ) :
    reducedNorm (MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val f)) =
      reducedNorm (entryCoords aD aE f) := by
  rw [entry_eq_translate_subgroup aD aE, reducedNorm_translateKernel, reducedNorm_subgroupKernel]

/-- The scalar unconditional entry norm is also exactly the stabilizer norm. -/
theorem unconditionalScalarNorm_endpointEntry {o D E : X}
    (aD : Transporter (G := G) D o) (aE : Transporter (G := G) E o)
    (f : Transporter (G := G) D E →₀ ℂ) :
    unconditionalScalarNorm (MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val f)) =
      unconditionalScalarNorm (entryCoords aD aE f) := by
  rw [entry_eq_translate_subgroup aD aE, unconditionalScalarNorm_translateKernel,
    unconditionalScalarNorm_subgroupKernel]

end BC4lean.SL3Z.Endpoint
