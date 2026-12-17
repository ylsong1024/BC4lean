import BC4lean.SL3ZAuxBlockExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Dimension-free coordinate restriction and extension for finite endpoints -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {X Y Z I : Type*}

/-- Restriction of an ℓ² vector along an arbitrary coordinate embedding. -/
noncomputable def endpointRestrict (e : X ↪ Y) (ξ : L2Group Y) : L2Group X :=
  ⟨fun x => ξ (e x), (L2Group.mem_iff _).mpr
    ((L2Group.summable_norm_sq ξ).comp_injective e.injective)⟩

@[simp] theorem endpointRestrict_apply (e : X ↪ Y) (ξ : L2Group Y) (x : X) :
    endpointRestrict e ξ x = ξ (e x) := rfl

theorem norm_endpointRestrict_le (e : X ↪ Y) (ξ : L2Group Y) :
    ‖endpointRestrict e ξ‖ ≤ ‖ξ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2Group.norm_sq, L2Group.norm_sq]
  exact Summable.tsum_le_tsum_of_inj e e.injective (fun _ _ => sq_nonneg _)
    (fun _ => le_rfl) (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)

/-- Extend an ℓ² vector by zero off the coordinate image. -/
noncomputable def endpointExtend (e : X ↪ Y) (ξ : L2Group X) : L2Group Y := by
  let F := Function.extend e (fun x => ξ x) (fun _ => 0)
  refine ⟨F, (L2Group.mem_iff _).mpr ?_⟩
  apply (Function.Injective.summable_iff (g := e) e.injective ?_).mp
  · simpa [F, Function.comp_def, e.injective.extend_apply] using L2Group.summable_norm_sq ξ
  · intro y hy
    simp [F, Function.extend_apply' _ _ _ hy]

@[simp] theorem endpointExtend_apply_image (e : X ↪ Y) (ξ : L2Group X) (x : X) :
    endpointExtend e ξ (e x) = ξ x := by
  exact e.injective.extend_apply (fun x => ξ x) (fun _ => 0) x

theorem endpointExtend_apply_off_image (e : X ↪ Y) (ξ : L2Group X) (y : Y)
    (hy : y ∉ Set.range e) : endpointExtend e ξ y = 0 := by
  exact Function.extend_apply' (fun x => ξ x) (fun _ => 0) y hy

@[simp] theorem norm_endpointExtend (e : X ↪ Y) (ξ : L2Group X) :
    ‖endpointExtend e ξ‖ = ‖ξ‖ := by
  have h : ‖endpointExtend e ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [L2Group.norm_sq, L2Group.norm_sq]
    have hs := Function.Injective.tsum_eq
      (f := fun y : Y => ‖endpointExtend e ξ y‖ ^ 2)
      (g := e) e.injective (by
        intro y hy
        by_contra hn
        exact hy (by simp [endpointExtend_apply_off_image e ξ y hn]))
    simpa only [endpointExtend_apply_image] using hs.symm
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

noncomputable def endpointRestrictLinear (e : X ↪ Y) : L2Group Y →ₗ[ℂ] L2Group X where
  toFun := endpointRestrict e
  map_add' a b := by apply lp.ext; rfl
  map_smul' c a := by apply lp.ext; rfl

noncomputable def endpointExtendLinear (e : X ↪ Y) : L2Group X →ₗ[ℂ] L2Group Y where
  toFun := endpointExtend e
  map_add' a b := by
    apply lp.ext
    funext y
    by_cases h : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := h
      simp
    · simp [endpointExtend_apply_off_image, h]
  map_smul' c a := by
    apply lp.ext
    funext y
    by_cases h : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := h
      simp
    · simp [endpointExtend_apply_off_image, h]

variable [Fintype I]

noncomputable def matrixEndpointRestrict (e : X ↪ Y) :
    PiLp 2 (fun _ : I => L2Group Y) →L[ℂ] PiLp 2 (fun _ : I => L2Group X) := by
  let F : PiLp 2 (fun _ : I => L2Group Y) →ₗ[ℂ] PiLp 2 (fun _ : I => L2Group X) :=
    { toFun := fun ξ => WithLp.toLp 2 (fun i => endpointRestrict e (ξ i))
      map_add' := fun a b => PiLp.ext (fun i => (endpointRestrictLinear e).map_add (a i) (b i))
      map_smul' := fun c a => PiLp.ext (fun i => (endpointRestrictLinear e).map_smul c (a i)) }
  refine F.mkContinuous 1 (fun ξ => ?_)
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_endpointRestrict_le e (ξ i)))

noncomputable def matrixEndpointExtend (e : X ↪ Y) :
    PiLp 2 (fun _ : I => L2Group X) →L[ℂ] PiLp 2 (fun _ : I => L2Group Y) := by
  let F : PiLp 2 (fun _ : I => L2Group X) →ₗ[ℂ] PiLp 2 (fun _ : I => L2Group Y) :=
    { toFun := fun ξ => WithLp.toLp 2 (fun i => endpointExtend e (ξ i))
      map_add' := fun a b => PiLp.ext (fun i => (endpointExtendLinear e).map_add (a i) (b i))
      map_smul' := fun c a => PiLp.ext (fun i => (endpointExtendLinear e).map_smul c (a i)) }
  refine F.mkContinuous 1 (fun ξ => ?_)
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_endpointExtend e (ξ i)).le)

@[simp] theorem matrixEndpointRestrict_apply (e : X ↪ Y)
    (ξ : PiLp 2 (fun _ : I => L2Group Y)) (i : I) (x : X) :
    matrixEndpointRestrict e ξ i x = ξ i (e x) := rfl

@[simp] theorem matrixEndpointExtend_apply_image (e : X ↪ Y)
    (ξ : PiLp 2 (fun _ : I => L2Group X)) (i : I) (x : X) :
    matrixEndpointExtend e ξ i (e x) = ξ i x := endpointExtend_apply_image e (ξ i) x

theorem matrixEndpointExtend_apply_off_image (e : X ↪ Y)
    (ξ : PiLp 2 (fun _ : I => L2Group X)) (i : I) (y : Y) (hy : y ∉ Set.range e) :
    matrixEndpointExtend e ξ i y = 0 := endpointExtend_apply_off_image e (ξ i) y hy

theorem norm_matrixEndpointRestrict_le (e : X ↪ Y) :
    ‖matrixEndpointRestrict (I := I) e‖ ≤ 1 := by
  apply LinearMap.mkContinuous_norm_le _ (by norm_num)
  intro ξ
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_endpointRestrict_le e (ξ i)))

theorem norm_matrixEndpointExtend_le (e : X ↪ Y) :
    ‖matrixEndpointExtend (I := I) e‖ ≤ 1 := by
  apply LinearMap.mkContinuous_norm_le _ (by norm_num)
  intro ξ
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum (fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_endpointExtend e (ξ i)).le)

/-- Apply an endpoint coordinate embedding only on the label variable,
leaving the group variable unchanged. -/
def endpointFiberEmbedding (G : Type*) (e : X ↪ Y) : (G × X) ↪ (G × Y) where
  toFun p := (p.1, e p.2)
  inj' := fun _ _ h => Prod.ext (congrArg (fun z : G × Y => z.1) h) (e.injective (congrArg (fun z : G × Y => z.2) h))

@[simp] theorem endpointFiberEmbedding_apply {G : Type*} (e : X ↪ Y) (g : G) (x : X) :
    endpointFiberEmbedding G e (g, x) = (g, e x) := rfl

/-- Relabel a selected common subset E from the input labels to the
output labels. The unselected output coordinates are zero. -/
noncomputable def matrixRelabelEndpoints {G E : Type*} (inCoord : E ↪ X) (outCoord : E ↪ Y) :
    PiLp 2 (fun _ : I => L2Group (G × X)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × Y)) :=
  (matrixEndpointExtend (endpointFiberEmbedding G outCoord)).comp
    (matrixEndpointRestrict (endpointFiberEmbedding G inCoord))

theorem norm_matrixRelabelEndpoints_le {G E : Type*} (inCoord : E ↪ X) (outCoord : E ↪ Y) :
    ‖matrixRelabelEndpoints (G := G) (I := I) inCoord outCoord‖ ≤ 1 := by
  unfold matrixRelabelEndpoints
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [one_mul] using
    mul_le_mul (norm_matrixEndpointExtend_le (I := I) (endpointFiberEmbedding G outCoord))
      (norm_matrixEndpointRestrict_le (I := I) (endpointFiberEmbedding G inCoord)) (norm_nonneg _) zero_le_one

@[simp] theorem matrixRelabelEndpoints_apply {G E : Type*}
    (inCoord : E ↪ X) (outCoord : E ↪ Y)
    (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (i : I) (g : G) (d : E) :
    matrixRelabelEndpoints inCoord outCoord ξ i (g, outCoord d) = ξ i (g, inCoord d) := by
  unfold matrixRelabelEndpoints
  rw [ContinuousLinearMap.comp_apply, ← endpointFiberEmbedding_apply outCoord,
    matrixEndpointExtend_apply_image, matrixEndpointRestrict_apply]
  rfl

theorem matrixRelabelEndpoints_apply_off_image {G E : Type*}
    (inCoord : E ↪ X) (outCoord : E ↪ Y)
    (ξ : PiLp 2 (fun _ : I => L2Group (G × X))) (i : I) (g : G) (d : Y)
    (hd : d ∉ Set.range outCoord) :
    matrixRelabelEndpoints inCoord outCoord ξ i (g, d) = 0 := by
  apply matrixEndpointExtend_apply_off_image
  rintro ⟨⟨h,x⟩, hp⟩
  exact hd ⟨x, congrArg Prod.snd hp⟩

/-- Compressing any bounded operator costs no extra constant when each
endpoint is embedded in the auxiliary Hilbert space. -/
theorem norm_endpoint_compress_le {W : Type*} (u : X ↪ Y) (v : Z ↪ W)
    (T : PiLp 2 (fun _ : I => L2Group Y) →L[ℂ] PiLp 2 (fun _ : I => L2Group W)) :
    ‖(matrixEndpointRestrict v).comp (T.comp (matrixEndpointExtend u))‖ ≤ ‖T‖ := by
  have h := (ContinuousLinearMap.opNorm_comp_le T (matrixEndpointExtend u)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_matrixEndpointExtend_le u))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_matrixEndpointRestrict_le v) h (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

variable {G J : Type*} [Fintype J]

private noncomputable def unflattenLabelState
    (ξ : PiLp 2 (fun _ : I × J => L2Group G)) :
    PiLp 2 (fun _ : I => L2Group (G × J)) :=
  WithLp.toLp 2 (fun i => ∑ j, labelVector j (ξ (i,j)))

omit [Fintype I] in
private theorem unflattenLabelState_apply
    (ξ : PiLp 2 (fun _ : I × J => L2Group G)) (i : I) (g : G) (j : J) :
    unflattenLabelState ξ i (g,j) = ξ (i,j) g := by
  change labelSliceLinear j (∑ k, labelVector k (ξ (i,k))) g = _
  rw [map_sum, Finset.sum_eq_single j]
  · exact congrArg (fun z : L2Group G => z g) (labelSlice_labelVector j _)
  · intro k _ hk
    apply lp.ext
    funext x
    exact labelVector_apply_ne k j (Ne.symm hk) (ξ (i,k)) x
  · simp

/-- Regrouping the finite auxiliary coordinate into the group-label
fiber preserves exactly the Euclidean operator space norm. -/
noncomputable def flattenLabelState :
    PiLp 2 (fun _ : I => L2Group (G × J)) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : I × J => L2Group G) where
  toFun ξ := WithLp.toLp 2 (fun ij => labelSlice (ξ ij.1) ij.2)
  invFun := unflattenLabelState
  left_inv ξ := by
    apply PiLp.ext
    intro i
    apply lp.ext
    funext p
    obtain ⟨g,j⟩ := p
    exact unflattenLabelState_apply _ i g j
  right_inv ξ := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    apply lp.ext
    funext g
    exact unflattenLabelState_apply _ i g j
  map_add' a b := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact (labelSliceLinear j).map_add (a i) (b i)
  map_smul' c a := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact (labelSliceLinear j).map_smul c (a i)
  norm_map' ξ := by
    have h : ‖WithLp.toLp 2 (fun ij : I × J => labelSlice (ξ ij.1) ij.2)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sq_labelSlice (ξ i), tsum_fintype]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

@[simp] theorem flattenLabelState_apply
    (ξ : PiLp 2 (fun _ : I => L2Group (G × J))) (i : I) (g : G) (j : J) :
    flattenLabelState ξ (i,j) g = ξ i (g,j) := rfl

@[simp] theorem flattenLabelState_symm_apply
    (ξ : PiLp 2 (fun _ : I × J => L2Group G)) (i : I) (g : G) (j : J) :
    flattenLabelState.symm ξ i (g,j) = ξ (i,j) g := unflattenLabelState_apply ξ i g j

/-- Re-expressing an amplified regular operator on group-label fibers
does not alter its operator norm. -/
noncomputable def onLabelFibers
    (T : PiLp 2 (fun _ : I × J => L2Group G) →L[ℂ] PiLp 2 (fun _ : I × J => L2Group G)) :
    PiLp 2 (fun _ : I => L2Group (G × J)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × J)) :=
  flattenLabelState.symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp flattenLabelState.toLinearIsometry.toContinuousLinearMap)

theorem norm_onLabelFibers
    (T : PiLp 2 (fun _ : I × J => L2Group G) →L[ℂ] PiLp 2 (fun _ : I × J => L2Group G)) :
    ‖onLabelFibers T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    change ‖flattenLabelState.symm (T (flattenLabelState ξ))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (flattenLabelState ξ)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro ξ
    have h := (onLabelFibers T).le_opNorm (flattenLabelState.symm ξ)
    change ‖flattenLabelState.symm (T (flattenLabelState (flattenLabelState.symm ξ)))‖ ≤ _ at h
    simpa only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using h

end BC4lean.SL3Z
