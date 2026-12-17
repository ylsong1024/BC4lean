import BC4lean.SL3ZEndpointCompression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The actual grouped deformation on group-label fibers -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal unitInterval Classical

variable {G L M J : Type*} [Group G] [MulAction G L]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]

/-- Specialization of (5.5) to the grouped matrix chain, before any
estimate or replacement of the auxiliary coefficient. -/
noncomputable def groupedDeformationKernel (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (left right : List G → L → J)
    (o special : J) (t : I) : Matrix (M × J) (M × J) (GroupAlgebra G) :=
  deformTupleKernel (matrixKernelWords as) id (matrixKernelWordCoeff as) B left right o special t

/-- The grouped deformed kernel in the reduced regular representation
on group-label fibers. -/
noncomputable def groupedDeformationOperator (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (left right : List G → L → J)
    (o special : J) (t : I) :
    PiLp 2 (fun _ : M => L2Group (G × J)) →L[ℂ] PiLp 2 (fun _ : M => L2Group (G × J)) :=
  onLabelFibers (matrixAction (Matrix.of (fun ij kl =>
    integratedRepresentation (groupedDeformationKernel B as left right o special t ij kl))))

theorem norm_groupedDeformationOperator_eq (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (left right : List G → L → J)
    (o special : J) (t : I) :
    ‖groupedDeformationOperator B as left right o special t‖ =
      reducedMatrixNorm (groupedDeformationKernel B as left right o special t) :=
  norm_onLabelFibers _

theorem groupedDeformationOperator_apply (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (left right : List G → L → J)
    (o special : J) (t : I) (ξ : PiLp 2 (fun _ : M => L2Group (G × J)))
    (i : M) (x : G) (d : J) :
    groupedDeformationOperator B as left right o special t ξ i (x,d) =
      ∑ gs ∈ matrixKernelWords as, ∑ kl : M × J,
        (matrixKernelWordCoeff as gs i kl.1 *
          gridAuxMatrix gs B (left gs) (right gs) o special t d kl.2) *
          ξ kl.1 (gs.prod⁻¹ * x, kl.2) := by
  unfold groupedDeformationOperator onLabelFibers
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, flattenLabelState_symm_apply, matrixAction_apply,
    Matrix.of_apply, groupedDeformationKernel, deformTupleKernel, id_eq,
    map_sum, integratedRepresentation_single, sum_apply, smul_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    regularOperator_apply]
  rw [Finset.sum_comm]
  rfl

/-- A common finite set of endpoints for all actual words. A distinguished
label is included even if no word has a frequent trajectory. -/
noncomputable def groupedEndpointSet (B : Finset L) (special : L)
    (as : List (Matrix M M (GroupAlgebra G))) : Finset L :=
  insert special ((matrixKernelWords as).biUnion (fun gs =>
    gridFrequent gs B ∪ (gridFrequent gs B).image (cutTrajectory gs gs.length)))

theorem mem_groupedEndpointSet_left (B : Finset L) (special : L)
    (as : List (Matrix M M (GroupAlgebra G))) {gs : List G} {D : L}
    (hgs : gs ∈ matrixKernelWords as) (hD : D ∈ gridFrequent gs B) :
    D ∈ groupedEndpointSet B special as :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨gs, hgs, Finset.mem_union_left _ hD⟩)

theorem mem_groupedEndpointSet_right (B : Finset L) (special : L)
    (as : List (Matrix M M (GroupAlgebra G))) {gs : List G} {D : L}
    (hgs : gs ∈ matrixKernelWords as) (hD : D ∈ gridFrequent gs B) :
    gs.prod⁻¹ • D ∈ groupedEndpointSet B special as := by
  have h : cutTrajectory gs gs.length D ∈ groupedEndpointSet B special as :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨gs, hgs, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hD)⟩)
  simpa [cutTrajectory] using h

/-- Use one distinguished coordinate for the old state and one shared
coordinate for each actual finite label. -/
noncomputable def encodeEndpoint (E : Finset L) (D : L) : Option {D // D ∈ E} :=
  if h : D ∈ E then some ⟨D,h⟩ else none

@[simp] theorem encodeEndpoint_mem (E : Finset L) (D : L) (h : D ∈ E) :
    encodeEndpoint E D = some ⟨D,h⟩ := dif_pos h

@[simp] theorem encodeEndpoint_notMem (E : Finset L) (D : L) (h : D ∉ E) :
    encodeEndpoint E D = none := dif_neg h

end BC4lean.SL3Z
