import BC4lean.SL3ZOrbitBlockClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The adjoint of a completed finite orbit block -/

namespace BC4lean.SL3Z
open Set

variable {G X I : Type*} [Group G] [MulAction G X] {label : I → X} {o : X}

namespace Endpoint

/-- Conjugate finite coefficients and reverse the transporter. -/
noncomputable def entryAdjoint {D E : X} (f : Transporter (G := G) D E →₀ ℂ) :
    Transporter (G := G) E D →₀ ℂ :=
  Finsupp.mapDomain reverse (f.mapRange (star : ℂ → ℂ) (star_zero ℂ))

private theorem reindex_entryAdjoint {H : Type*} [Group H] {D E : X}
    (q : Transporter (G := G) D E → H) (q' : Transporter (G := G) E D → H)
    (hq : ∀ g, q' (reverse g) = (q g)⁻¹) (f : Transporter (G := G) D E →₀ ℂ) :
    (MonoidAlgebra.ofCoeff (Finsupp.mapDomain q' (entryAdjoint f)) : GroupAlgebra H) =
      star (MonoidAlgebra.ofCoeff (Finsupp.mapDomain q f) : GroupAlgebra H) := by
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain q' (Finsupp.mapDomain reverse (f.mapRange _ _)) =
    Finsupp.equivMapDomain (Equiv.inv H)
      ((Finsupp.mapDomain q f).mapRange (star : ℂ → ℂ) (star_zero ℂ))
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_mapRange _ f _ _ star_add,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext g
  exact hq g

/-- The matrix adjoint transposes the endpoints as well as reversing the transporter. -/
noncomputable def blockAdjoint (a : Block (G := G) (R := ℂ) label) :
    Block (G := G) (R := ℂ) label :=
  fun i j => entryAdjoint (a j i)

theorem ambientBlock_adjoint (a : Block (G := G) (R := ℂ) label) (i j : I) :
    ambientBlock (blockAdjoint a) i j = star (ambientBlock a j i) :=
  reindex_entryAdjoint Subtype.val Subtype.val (fun _ => rfl) (a j i)

theorem blockCoords_adjoint (u : ∀ i, Transporter (G := G) (label i) o)
    (a : Block (G := G) (R := ℂ) label) (i j : I) :
    blockCoords u (blockAdjoint a) i j = star (blockCoords u a j i) := by
  simp only [blockCoords, AddEquiv.coe_mk, entryCoords, AddEquiv.trans_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    MonoidAlgebra.coeffAddEquiv_symm_apply]
  apply reindex_entryAdjoint
  intro g
  apply Subtype.ext
  exact congrArg Subtype.val (toStabilizer_reverse (u j) (u i) g)

end Endpoint

/-- The conjugate transpose on the finite product completion. -/
def orbitMatrixAdjoint {B : Type*} [Star B] (a : I → I → B) : I → I → B :=
  fun i j => star (a j i)

private theorem continuous_orbitMatrixAdjoint {B : Type*} [Star B] [TopologicalSpace B]
    [ContinuousStar B] : Continuous (orbitMatrixAdjoint (I := I) (B := B)) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private theorem maps_dense_adjoint {A B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [T2Space C] [Star B] [Star C] [ContinuousStar B] [ContinuousStar C]
    {g : A → I → I → B} {f : A → I → I → C} {F : (I → I → B) → I → I → C}
    (hg : DenseRange g) (hc : Continuous F) (hF : ∀ a, F (g a) = f a)
    {s : A → A} (hgS : ∀ a, g (s a) = orbitMatrixAdjoint (g a))
    (hfS : ∀ a, f (s a) = orbitMatrixAdjoint (f a)) (x : I → I → B) :
    F (orbitMatrixAdjoint x) = orbitMatrixAdjoint (F x) := by
  refine DenseRange.induction_on hg x (isClosed_eq (hc.comp continuous_orbitMatrixAdjoint)
    (continuous_orbitMatrixAdjoint.comp hc)) (fun a => ?_)
  rw [← hgS, hF, hF, hfS]

/-- The completed unconditional endpoint map preserves the matrix involution. -/
theorem unconditionalOrbitBlock_adjoint
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → UnconditionalCompletion (MulAction.stabilizer G o)) →
      (I → I → UnconditionalCompletion G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (unconditionalMatrixEntries (Endpoint.blockCoords u a)) =
        unconditionalMatrixEntries (Endpoint.ambientBlock a)) (x : I → I → _) :
    F (orbitMatrixAdjoint x) = orbitMatrixAdjoint (F x) := by
  refine maps_dense_adjoint (s := Endpoint.blockAdjoint) ?_ hc hF ?_ ?_ x
  · apply denseRange_unconditionalMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg unconditionalMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a
    funext i j
    simp only [unconditionalMatrixEntries, orbitMatrixAdjoint, Endpoint.blockCoords_adjoint,
      unconditionalCompletion_star_coe]
    rfl
  · intro a
    funext i j
    simp only [unconditionalMatrixEntries, orbitMatrixAdjoint, Endpoint.ambientBlock_adjoint,
      unconditionalCompletion_star_coe]
    rfl

/-- The completed reduced endpoint map preserves the matrix involution. -/
theorem reducedOrbitBlock_adjoint
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → ReducedGroupCStar (MulAction.stabilizer G o)) → (I → I → ReducedGroupCStar G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (reducedMatrixEntries (Endpoint.blockCoords u a)) =
        reducedMatrixEntries (Endpoint.ambientBlock a)) (x : I → I → _) :
    F (orbitMatrixAdjoint x) = orbitMatrixAdjoint (F x) := by
  refine maps_dense_adjoint (s := Endpoint.blockAdjoint) ?_ hc hF ?_ ?_ x
  · apply denseRange_reducedMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg reducedMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a
    funext i j
    simp only [reducedMatrixEntries, orbitMatrixAdjoint, Endpoint.blockCoords_adjoint, map_star]
  · intro a
    funext i j
    simp only [reducedMatrixEntries, orbitMatrixAdjoint, Endpoint.ambientBlock_adjoint, map_star]

private theorem maps_dense_add {A B C : Type*} [Add A] [Add B] [Add C]
    [TopologicalSpace B] [TopologicalSpace C] [T2Space C] [ContinuousAdd B] [ContinuousAdd C]
    {g : A → B} {f : A → C} {F : B → C} (hg : DenseRange g) (hc : Continuous F)
    (hF : ∀ a, F (g a) = f a) (hgA : ∀ a b, g (a + b) = g a + g b)
    (hfA : ∀ a b, f (a + b) = f a + f b) :
    ∀ x y, F (x + y) = F x + F y := by
  refine DenseRange.induction_on₂ hg ?_ (fun a b => ?_)
  · exact isClosed_eq (hc.comp (continuous_fst.add continuous_snd)) (hc.fst'.add hc.snd')
  · rw [← hgA, hF, hF, hF, hfA]

theorem unconditionalOrbitBlock_add
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → UnconditionalCompletion (MulAction.stabilizer G o)) →
      (I → I → UnconditionalCompletion G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (unconditionalMatrixEntries (Endpoint.blockCoords u a)) =
        unconditionalMatrixEntries (Endpoint.ambientBlock a)) :
    ∀ x y, F (x + y) = F x + F y := by
  refine maps_dense_add ?_ hc hF ?_ ?_
  · apply denseRange_unconditionalMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg unconditionalMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a b
    rw [map_add]
    funext i j
    exact UniformSpace.Completion.coe_add (toUnconditionalFinite ((Endpoint.blockCoords u) a i j))
      (toUnconditionalFinite ((Endpoint.blockCoords u) b i j))
  · intro a b
    rw [map_add]
    funext i j
    exact UniformSpace.Completion.coe_add (toUnconditionalFinite (Endpoint.ambientBlock a i j))
      (toUnconditionalFinite (Endpoint.ambientBlock b i j))

theorem reducedOrbitBlock_add
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → ReducedGroupCStar (MulAction.stabilizer G o)) → (I → I → ReducedGroupCStar G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (reducedMatrixEntries (Endpoint.blockCoords u a)) =
        reducedMatrixEntries (Endpoint.ambientBlock a)) :
    ∀ x y, F (x + y) = F x + F y := by
  refine maps_dense_add ?_ hc hF ?_ ?_
  · apply denseRange_reducedMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg reducedMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a b
    rw [map_add]
    funext i j
    exact map_add integratedToReduced ((Endpoint.blockCoords u) a i j)
      ((Endpoint.blockCoords u) b i j)
  · intro a b
    rw [map_add]
    funext i j
    exact map_add integratedToReduced (Endpoint.ambientBlock a i j) (Endpoint.ambientBlock b i j)

end BC4lean.SL3Z
