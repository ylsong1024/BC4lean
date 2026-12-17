import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Transport coordinates for the endpoint blocks

For the rational-subspace endpoint algebra of the SL(3, ℤ) manuscript, an entry
in row (D), column (E) can be supported only on elements taking (E) to (D).
The lemma below verifies the orbit-block change of coordinates at the level of
individual group elements, including compatibility with all summands of a product.
It does not assert any comparison of completed algebras or their K-theory.
-/

namespace BC4lean.SL3Z

/-- The discrete group in the manuscript, before equipping it with its topology. -/
abbrev Gamma := Matrix.SpecialLinearGroup (Fin 3) ℤ

/-- The matrix group satisfies the countability hypothesis of canonical assembly. -/
theorem gamma_countable : Countable Gamma := by
  change Countable {g : Matrix (Fin 3) (Fin 3) ℤ // g.det = 1}
  let f : {g : Matrix (Fin 3) (Fin 3) ℤ // g.det = 1} → (Fin 3 → Fin 3 → ℤ) :=
    fun g i j => g.val i j
  exact Function.Injective.countable (f := f) (fun _ _ h => Subtype.ext h)

end BC4lean.SL3Z

namespace BC4lean.SL3Z.Endpoint

variable {G X : Type*} [Group G] [MulAction G X]

/-- Group elements allowed in the entry with target `D` and source `E`. -/
abbrev Transporter (D E : X) := {g : G // g • E = D}

/-- Compose two allowed coefficients, in the same order as matrix multiplication. -/
def comp {D E F : X} (g : Transporter (G := G) D E)
    (h : Transporter (G := G) E F) : Transporter (G := G) D F :=
  ⟨g.val * h.val, by rw [mul_smul, h.property, g.property]⟩

/-- Transporters between two labels lie over the stabilizer of their common
orbit representative. The forward coordinate is `aD⁻¹ * g * aE`. -/
def toStabilizer {o D E : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) :
    Transporter (G := G) D E ≃ Transporter (G := G) o o where
  toFun g := ⟨aD.val⁻¹ * g.val * aE.val, by
    calc
      (aD.val⁻¹ * g.val * aE.val) • o =
          aD.val⁻¹ • (g.val • (aE.val • o)) := by simp only [mul_smul]
      _ = aD.val⁻¹ • (g.val • E) := congrArg (fun x : X => aD.val⁻¹ • (g.val • x)) aE.property
      _ = aD.val⁻¹ • D := congrArg _ g.property
      _ = aD.val⁻¹ • (aD.val • o) := congrArg _ aD.property.symm
      _ = o := inv_smul_smul _ _⟩
  invFun h := ⟨aD.val * h.val * aE.val⁻¹, by
    have he : aE.val⁻¹ • E = o :=
      (congrArg (fun x : X => aE.val⁻¹ • x) aE.property.symm).trans (inv_smul_smul _ _)
    simp only [mul_smul, he, h.property, aD.property]⟩
  left_inv g := by
    apply Subtype.ext
    change aD.val * (aD.val⁻¹ * g.val * aE.val) * aE.val⁻¹ = g.val
    group
  right_inv h := by
    apply Subtype.ext
    change aD.val⁻¹ * (aD.val * h.val * aE.val⁻¹) * aE.val = h.val
    group

/-- The codomain is the actual Mathlib stabilizer subgroup. -/
def toOrbitStabilizer {o D E : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) :
    Transporter (G := G) D E ≃ MulAction.stabilizer G o :=
  toStabilizer aD aE

/-- The change of coordinates preserves composition, including the cancellation
of the intermediate row/column coordinate. -/
theorem toStabilizer_comp {o D E F : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) (aF : Transporter (G := G) F o)
    (g : Transporter (G := G) D E) (h : Transporter (G := G) E F) :
    toStabilizer aD aF (comp g h) =
      comp (toStabilizer aD aE g) (toStabilizer aE aF h) := by
  apply Subtype.ext
  change aD.val⁻¹ * (g.val * h.val) * aF.val =
    (aD.val⁻¹ * g.val * aE.val) * (aE.val⁻¹ * h.val * aF.val)
  group

/-- Reversing a group coefficient and swapping its source and target. -/
def reverse {D E : X} (g : Transporter (G := G) D E) :
    Transporter (G := G) E D :=
  ⟨g.val⁻¹,
    (congrArg (fun x : X => g.val⁻¹ • x) g.property.symm).trans (inv_smul_smul _ _)⟩

/-- Compatibility with the group-coordinate part of the endpoint involution. -/
theorem toStabilizer_reverse {o D E : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) (g : Transporter (G := G) D E) :
    toStabilizer aE aD (reverse g) = reverse (toStabilizer aD aE g) := by
  apply Subtype.ext
  change aE.val⁻¹ * g.val⁻¹ * aD.val = (aD.val⁻¹ * g.val * aE.val)⁻¹
  group

end BC4lean.SL3Z.Endpoint
