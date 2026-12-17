import BC4lean.SL3ZMatrixCompletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The completed ambient orbit block in finite-product coordinates -/

namespace BC4lean.SL3Z

open Set

private theorem extend_isometric_range {A B C : Type*}
    [MetricSpace B] [CompleteSpace B] [MetricSpace C] [CompleteSpace C]
    (g : A → B) (f : A → C) (hg : DenseRange g)
    (hd : ∀ a b, dist (f a) (f b) = dist (g a) (g b)) :
    ∃ F : B → C, Isometry F ∧ (∀ a, F (g a) = f a) ∧ range F = closure (range f) := by
  let : PseudoMetricSpace A := PseudoMetricSpace.induced g inferInstance
  have gi : Isometry g := Isometry.of_dist_eq fun _ _ => rfl
  have fi : Isometry f := Isometry.of_dist_eq hd
  let hdi : IsDenseInducing g := ⟨gi.isUniformInducing.isInducing, hg⟩
  let F : B → C := hdi.extend f
  have Fg (a : A) : F (g a) = f a := hdi.extend_eq fi.continuous a
  have Fc : Continuous F :=
    (uniformContinuous_uniformly_extend gi.isUniformInducing hg fi.uniformContinuous).continuous
  have Fi : Isometry F := by
    apply Isometry.of_dist_eq
    refine DenseRange.induction_on₂ hg ?_ (fun a b => ?_)
    · exact isClosed_eq (Fc.fst'.dist Fc.snd') (continuous_fst.dist continuous_snd)
    · rw [Fg, Fg, hd]
  refine ⟨F, Fi, Fg, le_antisymm ?_ ?_⟩
  · rintro _ ⟨b, rfl⟩
    refine DenseRange.induction_on hg b (isClosed_closure.preimage Fc) (fun a => ?_)
    rw [Fg]
    exact subset_closure ⟨a, rfl⟩
  · apply closure_minimal _ Fi.isClosedEmbedding.isClosed_range
    rintro _ ⟨a, rfl⟩
    exact ⟨g a, Fg a⟩

variable {G I X : Type*} [Group G] [Fintype I] [MulAction G X]
variable {label : I → X} {o : X}

theorem exists_unconditionalOrbitBlock_isometry
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o) :
    ∃ F : (I → I → UnconditionalCompletion (MulAction.stabilizer G o)) →
        (I → I → UnconditionalCompletion G),
      Isometry F ∧
      (∀ a : Endpoint.Block (G := G) (R := ℂ) label,
        F (unconditionalMatrixEntries (Endpoint.blockCoords u a)) =
          unconditionalMatrixEntries (Endpoint.ambientBlock a)) ∧
      range F = closure (range (fun a : Endpoint.Block (G := G) (R := ℂ) label =>
        unconditionalMatrixEntries (Endpoint.ambientBlock a))) := by
  apply extend_isometric_range
  · apply denseRange_unconditionalMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg unconditionalMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · exact dist_unconditionalMatrixEntries_endpoint u

theorem exists_reducedOrbitBlock_isometry
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o) :
    ∃ F : (I → I → ReducedGroupCStar (MulAction.stabilizer G o)) →
        (I → I → ReducedGroupCStar G),
      Isometry F ∧
      (∀ a : Endpoint.Block (G := G) (R := ℂ) label,
        F (reducedMatrixEntries (Endpoint.blockCoords u a)) =
          reducedMatrixEntries (Endpoint.ambientBlock a)) ∧
      range F = closure (range (fun a : Endpoint.Block (G := G) (R := ℂ) label =>
        reducedMatrixEntries (Endpoint.ambientBlock a))) := by
  apply extend_isometric_range
  · apply denseRange_reducedMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg reducedMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · exact dist_reducedMatrixEntries_endpoint u

/-- Row-by-column multiplication in the finite product model. -/
def orbitMatrixMul {R : Type*} [NonUnitalNonAssocSemiring R] (a b : I → I → R) :
    I → I → R := fun i j => ∑ k, a i k * b k j

private theorem continuous_orbitMatrixMul {R : Type*} [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : (I → I → R) × (I → I → R) => orbitMatrixMul p.1 p.2) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  refine continuous_finsetSum _ fun k _ => ?_
  fun_prop

private theorem maps_dense_product {A B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [T2Space C] {g : A → B} {f : A → C} {F : B → C} (hg : DenseRange g)
    (hc : Continuous F) (hF : ∀ a, F (g a) = f a)
    {mA : A → A → A} {mB : B → B → B} {mC : C → C → C}
    (hB : Continuous (fun p : B × B => mB p.1 p.2))
    (hC : Continuous (fun p : C × C => mC p.1 p.2))
    (hgM : ∀ a b, g (mA a b) = mB (g a) (g b))
    (hfM : ∀ a b, f (mA a b) = mC (f a) (f b)) :
    ∀ x y, F (mB x y) = mC (F x) (F y) := by
  refine DenseRange.induction_on₂ hg ?_ (fun a b => ?_)
  · exact isClosed_eq (hc.comp hB) (hC.comp (hc.fst'.prodMk hc.snd'))
  · rw [← hgM, hF, hF, hF, hfM]

private theorem unconditionalMatrixEntries_mul
    (a b : Matrix I I (GroupAlgebra G)) :
    unconditionalMatrixEntries (a * b) =
      orbitMatrixMul (unconditionalMatrixEntries a) (unconditionalMatrixEntries b) := by
  funext i j
  let c : GroupAlgebra G →+* UnconditionalCompletion G :=
    { toFun := fun f => (toUnconditionalFinite f : UnconditionalCompletion G)
      map_zero' := (UniformSpace.Completion.coeRingHom : UnconditionalFinite G →+* _).map_zero
      map_one' := (UniformSpace.Completion.coeRingHom : UnconditionalFinite G →+* _).map_one
      map_add' := (UniformSpace.Completion.coeRingHom : UnconditionalFinite G →+* _).map_add
      map_mul' := (UniformSpace.Completion.coeRingHom : UnconditionalFinite G →+* _).map_mul }
  change c ((a * b) i j) = ∑ k, c (a i k) * c (b k j)
  simp only [Matrix.mul_apply, map_sum, map_mul]

private theorem reducedMatrixEntries_mul
    (a b : Matrix I I (GroupAlgebra G)) :
    reducedMatrixEntries (a * b) =
      orbitMatrixMul (reducedMatrixEntries a) (reducedMatrixEntries b) := by
  funext i j
  simp only [reducedMatrixEntries, orbitMatrixMul, Matrix.mul_apply, map_sum, map_mul]

/-- Any continuous extension of the finite unconditional endpoint map is
multiplicative for the completed matrix product. -/
theorem unconditionalOrbitBlock_mul
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → UnconditionalCompletion (MulAction.stabilizer G o)) →
      (I → I → UnconditionalCompletion G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (unconditionalMatrixEntries (Endpoint.blockCoords u a)) =
        unconditionalMatrixEntries (Endpoint.ambientBlock a)) :
    ∀ a b, F (orbitMatrixMul a b) = orbitMatrixMul (F a) (F b) := by
  refine maps_dense_product (mA := Endpoint.blockMul) ?_ hc hF
    continuous_orbitMatrixMul continuous_orbitMatrixMul ?_ ?_
  · apply denseRange_unconditionalMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg unconditionalMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a b
    rw [Endpoint.blockCoords_mul, unconditionalMatrixEntries_mul]
  · intro a b
    rw [Endpoint.ambientBlock_mul, unconditionalMatrixEntries_mul]

/-- The corresponding multiplicativity on the reduced closed block. -/
theorem reducedOrbitBlock_mul
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → ReducedGroupCStar (MulAction.stabilizer G o)) →
      (I → I → ReducedGroupCStar G)}
    (hc : Continuous F)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (reducedMatrixEntries (Endpoint.blockCoords u a)) =
        reducedMatrixEntries (Endpoint.ambientBlock a)) :
    ∀ a b, F (orbitMatrixMul a b) = orbitMatrixMul (F a) (F b) := by
  refine maps_dense_product (mA := Endpoint.blockMul) ?_ hc hF
    continuous_orbitMatrixMul continuous_orbitMatrixMul ?_ ?_
  · apply denseRange_reducedMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg reducedMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  · intro a b
    rw [Endpoint.blockCoords_mul, reducedMatrixEntries_mul]
  · intro a b
    rw [Endpoint.ambientBlock_mul, reducedMatrixEntries_mul]

/-- The completed unconditional-to-reduced comparison in finite matrix coordinates. -/
noncomputable def orbitMatrixComparison (a : I → I → UnconditionalCompletion G) :
    I → I → ReducedGroupCStar G :=
  fun i j => unconditionalComparison (a i j)

omit [Fintype I] in
private theorem continuous_orbitMatrixComparison :
    Continuous (orbitMatrixComparison (I := I) (G := G)) :=
  continuous_pi fun i => continuous_pi fun j => continuous_unconditionalComparison.comp
    ((continuous_apply j).comp (continuous_apply i))

omit [Fintype I] in
@[simp] theorem orbitMatrixComparison_entries (b : Matrix I I (GroupAlgebra G)) :
    orbitMatrixComparison (unconditionalMatrixEntries b) = reducedMatrixEntries b := by
  funext i j
  exact matrixEntries_comparison b i j

omit [Fintype I] in
/-- After closing up the ambient orbit block, its comparison map still agrees
with the stabilizer comparison. No K-theory conclusion is asserted here. -/
theorem orbitBlock_comparison
    (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    {F : (I → I → UnconditionalCompletion (MulAction.stabilizer G o)) →
      (I → I → UnconditionalCompletion G)}
    {H : (I → I → ReducedGroupCStar (MulAction.stabilizer G o)) →
      (I → I → ReducedGroupCStar G)} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      F (unconditionalMatrixEntries (Endpoint.blockCoords u a)) =
        unconditionalMatrixEntries (Endpoint.ambientBlock a))
    (hH : ∀ a : Endpoint.Block (G := G) (R := ℂ) label,
      H (reducedMatrixEntries (Endpoint.blockCoords u a)) =
        reducedMatrixEntries (Endpoint.ambientBlock a))
    (x : I → I → UnconditionalCompletion (MulAction.stabilizer G o)) :
    orbitMatrixComparison (F x) = H (orbitMatrixComparison x) := by
  have hd : DenseRange (fun a : Endpoint.Block (G := G) (R := ℂ) label =>
      unconditionalMatrixEntries (Endpoint.blockCoords u a)) := by
    apply denseRange_unconditionalMatrixEntries.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(Endpoint.blockCoords u).symm a, congrArg unconditionalMatrixEntries
      ((Endpoint.blockCoords u).apply_symm_apply a)⟩
  refine DenseRange.induction_on hd x
    (isClosed_eq (continuous_orbitMatrixComparison.comp hFc)
      (hHc.comp continuous_orbitMatrixComparison)) (fun a => ?_)
  change orbitMatrixComparison (F (unconditionalMatrixEntries (Endpoint.blockCoords u a))) =
    H (orbitMatrixComparison (unconditionalMatrixEntries (Endpoint.blockCoords u a)))
  rw [hF, orbitMatrixComparison_entries, orbitMatrixComparison_entries, hH]

end BC4lean.SL3Z
