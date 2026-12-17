import BC4lean.SL3ZEndpointTransport
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Finite-support convolution in one endpoint orbit block

This is the algebraic step before passing to either of the two analytic completions.
The multiplication is defined by composing supported group coefficients, not by
transporting a pre-existing multiplication from the stabilizer.
-/

namespace BC4lean.SL3Z.Endpoint

open scoped BigOperators

variable {G X R : Type*} [Group G] [MulAction G X] [Semiring R]

/-- Multiply finite coefficient families along a single intermediate label. -/
noncomputable def convolve {D E F : X} (f : Transporter (G := G) D E →₀ R)
    (h : Transporter (G := G) E F →₀ R) : Transporter (G := G) D F →₀ R :=
  f.sum fun g a => h.sum fun k b => Finsupp.single (comp g k) (a * b)

/-- Reindex finite coefficients by an injection into a group. If the three
injections respect composition, reindexing sends convolution to group-algebra
multiplication. This applies both to forgetting the transporter condition and
to using stabilizer coordinates. -/
theorem map_convolve {H : Type*} [Group H] {D E F : X}
    (qDE : Transporter (G := G) D E → H)
    (qEF : Transporter (G := G) E F → H)
    (qDF : Transporter (G := G) D F → H)
    (hiDE : Function.Injective qDE) (hiEF : Function.Injective qEF)
    (hq : ∀ g k, qDF (comp g k) = qDE g * qEF k)
    (f : Transporter (G := G) D E →₀ R) (h : Transporter (G := G) E F →₀ R) :
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain qDF (convolve f h)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain qDE f) *
        MonoidAlgebra.ofCoeff (Finsupp.mapDomain qEF h) := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.mul_def]
  simp only [MonoidAlgebra.coeff_finsuppSum,
    MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_mapDomain_index_inj hiDE]
  simp_rw [Finsupp.sum_mapDomain_index_inj hiEF]
  unfold convolve
  change Finsupp.mapDomain.addMonoidHom qDF _ = _
  simp only [map_finsuppSum, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hq]

/-- Zero extension realizes the transporter convolution as precisely the
ambient group-algebra multiplication. -/
theorem ambient_convolve {D E F : X}
    (f : Transporter (G := G) D E →₀ R) (h : Transporter (G := G) E F →₀ R) :
    MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (convolve f h)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val f) *
        MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val h) := by
  exact map_convolve _ _ _ Subtype.val_injective Subtype.val_injective (fun _ _ => rfl) f h

/-- Reindex the finite coefficients of one entry by the actual stabilizer. -/
noncomputable def entryCoords {o D E : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) :
    (Transporter (G := G) D E →₀ R) ≃+ MonoidAlgebra R (MulAction.stabilizer G o) :=
  (Finsupp.domCongr (toOrbitStabilizer aD aE)).trans MonoidAlgebra.coeffAddEquiv.symm

theorem entryCoords_convolve {o D E F : X} (aD : Transporter (G := G) D o)
    (aE : Transporter (G := G) E o) (aF : Transporter (G := G) F o)
    (f : Transporter (G := G) D E →₀ R) (h : Transporter (G := G) E F →₀ R) :
    entryCoords aD aF (convolve f h) = entryCoords aD aE f * entryCoords aE aF h := by
  simp only [entryCoords, AddEquiv.trans_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, MonoidAlgebra.coeffAddEquiv_symm_apply]
  exact map_convolve _ _ _ (toOrbitStabilizer aD aE).injective
    (toOrbitStabilizer aE aF).injective
    (fun g k => toStabilizer_comp aD aE aF g k) f h

variable {I : Type*}

/-- The entries of a finite orbit block, with the coefficient support encoded
by the dependent type of each entry. -/
abbrev Block (label : I → X) := ∀ i j : I, Transporter (G := G) (label i) (label j) →₀ R

/-- The usual row-by-column multiplication with a finite sum over middle labels. -/
noncomputable def blockMul [Fintype I] {label : I → X}
    (f h : Block (G := G) (R := R) label) : Block (G := G) (R := R) label :=
  fun i j => ∑ k, convolve (f i k) (h k j)

/-- Entrywise additive equivalence with matrices over the stabilizer group algebra. -/
noncomputable def blockCoords {label : I → X} {o : X}
    (a : ∀ i, Transporter (G := G) (label i) o) :
    Block (G := G) (R := R) label ≃+ Matrix I I (MonoidAlgebra R (MulAction.stabilizer G o)) where
  toFun f i j := entryCoords (a i) (a j) (f i j)
  invFun f i j := (entryCoords (a i) (a j)).symm (f i j)
  left_inv f := by funext i j; exact AddEquiv.symm_apply_apply _ _
  right_inv f := by funext i j; exact AddEquiv.apply_symm_apply _ _
  map_add' f h := by funext i j; exact map_add (entryCoords (a i) (a j)) _ _

/-- The additive equivalence identifies the actual finite-support convolution
matrix product with the usual matrix product over the stabilizer. -/
theorem blockCoords_mul [Fintype I] {label : I → X} {o : X}
    (a : ∀ i, Transporter (G := G) (label i) o) (f h : Block (G := G) (R := R) label) :
    blockCoords a (blockMul f h) = blockCoords a f * blockCoords a h := by
  apply Matrix.ext
  intro i j
  change entryCoords (a i) (a j) (∑ k, convolve (f i k) (h k j)) = _
  rw [map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => entryCoords_convolve (a i) (a k) (a j) _ _)

/-- Extend the entries of an orbit block by zero to the ambient group algebra. -/
noncomputable def ambientBlock {label : I → X} :
    Block (G := G) (R := R) label →+ Matrix I I (MonoidAlgebra R G) where
  toFun f i j := MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (f i j))
  map_zero' := by apply Matrix.ext; intro i j; simp
  map_add' f h := by
    apply Matrix.ext
    intro i j
    change MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (f i j + h i j)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (f i j)) +
        MonoidAlgebra.ofCoeff (Finsupp.mapDomain Subtype.val (h i j))
    rw [Finsupp.mapDomain_add, MonoidAlgebra.ofCoeff_add]

theorem ambientBlock_injective {label : I → X} :
    Function.Injective (ambientBlock (G := G) (R := R) (label := label)) := by
  intro f h eq
  funext i j
  apply Finsupp.mapDomain_injective Subtype.val_injective
  exact congrArg (fun m : Matrix I I (MonoidAlgebra R G) => (m i j).coeff) eq

/-- The image consists of precisely the matrices with the paper's entrywise
support condition, not a larger or smaller algebra. -/
theorem mem_range_ambientBlock_iff {label : I → X} (m : Matrix I I (MonoidAlgebra R G)) :
    m ∈ Set.range (ambientBlock (G := G) (R := R) (label := label)) ↔
      ∀ i j g, g ∈ (m i j).coeff.support → g • label j = label i := by
  classical
  constructor
  · rintro ⟨f, rfl⟩ i j g hg
    change g ∈ (Finsupp.mapDomain Subtype.val (f i j)).support at hg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
    exact k.property
  · intro hm
    refine ⟨fun i j => (m i j).coeff.subtypeDomain (fun g => g • label j = label i), ?_⟩
    apply Matrix.ext
    intro i j
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain Subtype.val
      ((m i j).coeff.subtypeDomain (fun g => g • label j = label i)) = (m i j).coeff
    have he := Finsupp.extendDomain_subtypeDomain _ (hm i j)
    rw [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.embDomain_eq_mapDomain] at he
    with_unfolding_all exact he

/-- Multiplication is also the one inherited from the ambient matrix algebra. -/
theorem ambientBlock_mul [Fintype I] {label : I → X}
    (f h : Block (G := G) (R := R) label) :
    ambientBlock (blockMul f h) = ambientBlock f * ambientBlock h := by
  apply Matrix.ext
  intro i j
  let e : (Transporter (G := G) (label i) (label j) →₀ R) →+ MonoidAlgebra R G :=
    MonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom Subtype.val)
  change e (∑ k, convolve (f i k) (h k j)) = _
  rw [map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => ambient_convolve (f i k) (h k j))

end BC4lean.SL3Z.Endpoint
