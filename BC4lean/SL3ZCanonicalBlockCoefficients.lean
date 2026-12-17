import BC4lean.SL3ZCanonicalEndpointBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-! # Pointwise kernels of the compressed endpoint blocks -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L M : Type*} [Group G] [MulAction G L] [Fintype M] [DecidableEq M]

local notation "H" E => PiLp 2 (fun _ : M => L2Group (G × Option {D // D ∈ E}))

@[simp] theorem endpointSubtypeEmbedding_apply (E : Finset L) (d : {D // D ∈ E}) :
    endpointSubtypeEmbedding E d = d.val := rfl

@[simp] theorem oldEndpointEmbedding_apply (G E : Type*) (x : G) :
    oldEndpointEmbedding G E x = (x, none) := rfl

omit [Group G] [MulAction G L] in
@[simp] theorem endpointSome_not_in_old_range (E : Finset L) (x : G) (d : {D // D ∈ E}) :
    (x, some d) ∉ Set.range (oldEndpointEmbedding G {D // D ∈ E}) := by
  rintro ⟨g, h⟩
  have he := congrArg (@Prod.snd G (Option {D // D ∈ E})) h
  contradiction

omit [Group G] [MulAction G L] [DecidableEq M] in
theorem canonicalLabelOutput_apply_some (E : Finset L)
    (ξ : PiLp 2 (fun _ : M => L2Group (G × L))) (i : M) (x : G) (d : {D // D ∈ E}) :
    matrixRelabelEndpoints (endpointSubtypeEmbedding E) Function.Embedding.some ξ i (x,some d) =
      ξ i (x,d.val) :=
  matrixRelabelEndpoints_apply (endpointSubtypeEmbedding E) Function.Embedding.some ξ i x d

theorem canonicalInitialLabelBlock_apply_none (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G) :
    canonicalInitialLabelBlock B E as ξ i (x, none) = 0 := by
  unfold canonicalInitialLabelBlock
  rw [ContinuousLinearMap.comp_apply]
  apply matrixRelabelEndpoints_apply_off_image
  simp [Function.Embedding.some]

theorem canonicalInitialLabelBlock_apply_some (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G)
    (d : {D // D ∈ E}) :
    canonicalInitialLabelBlock B E as ξ i (x, some d) =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j *
        ((if d.val ∈ gridFrequent gs B then 1 else 0) * ξ j (gs.prod⁻¹ * x, none)) := by
  unfold canonicalInitialLabelBlock
  rw [ContinuousLinearMap.comp_apply,
    canonicalLabelOutput_apply_some,
    ContinuousLinearMap.comp_apply, sum_initialLabelCutOperator_apply _ _ (frequentVisitWeight_zero _) as]
  simp only [matrixEndpointRestrict_apply, oldEndpointEmbedding_apply]
  apply Finset.sum_congr rfl
  intro gs hgs
  rw [← matrixKernelWords_length as gs hgs, frequentVisitWeight_eq_membership]

theorem canonicalTwoLabelBlock_apply_none (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G) :
    canonicalTwoLabelBlock B E as ξ i (x, none) = 0 := by
  unfold canonicalTwoLabelBlock
  rw [ContinuousLinearMap.comp_apply]
  apply matrixRelabelEndpoints_apply_off_image
  simp [Function.Embedding.some]

omit [Group G] [MulAction G L] [DecidableEq M] in
/-- Reading the relabeled input vector at an actual group-label point. -/
theorem canonicalLabelInput_apply (E : Finset L) (ξ : H E) (i : M) (x : G) (d : L) :
    matrixRelabelEndpoints Function.Embedding.some (endpointSubtypeEmbedding E) ξ i (x,d) =
    if h : d ∈ E then ξ i (x, some ⟨d,h⟩) else 0 := by
  by_cases hd : d ∈ E
  · rw [dif_pos hd]
    exact matrixRelabelEndpoints_apply Function.Embedding.some (endpointSubtypeEmbedding E)
      ξ i x ⟨d,hd⟩
  · rw [dif_neg hd]
    apply matrixRelabelEndpoints_apply_off_image
    exact fun ⟨d', he⟩ => hd (he ▸ d'.property)

theorem canonicalTwoLabelBlock_apply_some (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G)
    (d : {D // D ∈ E}) :
    canonicalTwoLabelBlock B E as ξ i (x, some d) =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * (if d.val ∈ gridFrequent gs B then 1 else 0) *
        (if h : gs.prod⁻¹ • d.val ∈ E then ξ j (gs.prod⁻¹ * x, some ⟨_,h⟩) else 0) := by
  unfold canonicalTwoLabelBlock
  rw [ContinuousLinearMap.comp_apply,
    canonicalLabelOutput_apply_some,
    ContinuousLinearMap.comp_apply, matrixMaskKernelChain_apply]
  simp only [canonicalLabelInput_apply]
  apply Finset.sum_congr rfl
  intro gs hgs
  have hl := matrixKernelWords_length as gs hgs
  have hm : (wordVisitCount B gs d.val : ZMod (as.length + 2)).val = wordVisitCount B gs d.val :=
    ZMod.val_natCast_of_lt ((wordVisitCount_le B gs d.val).trans_lt (by omega))
  simp only [hm]
  rw [← hl, frequentVisitWeight_eq_membership]

theorem canonicalFinalLabelBlock_apply_some (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G)
    (d : {D // D ∈ E}) :
    canonicalFinalLabelBlock B E as ξ i (x, some d) = 0 := by
  unfold canonicalFinalLabelBlock
  rw [ContinuousLinearMap.comp_apply]
  exact matrixEndpointExtend_apply_off_image _ _ _ _ (endpointSome_not_in_old_range E x d)

theorem canonicalFinalLabelBlock_apply_none (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G) :
    canonicalFinalLabelBlock B E as ξ i (x, none) =
      ∑ gs ∈ matrixKernelWords as, ∑ D ∈ gridFrequent gs B, ∑ j,
        matrixKernelWordCoeff as gs i j *
        (if h : gs.prod⁻¹ • D ∈ E then ξ j (gs.prod⁻¹ * x, some ⟨_,h⟩) else 0) := by
  unfold canonicalFinalLabelBlock
  rw [ContinuousLinearMap.comp_apply]
  change matrixEndpointExtend (oldEndpointEmbedding G {D // D ∈ E}) _
    i (oldEndpointEmbedding G {D // D ∈ E} x) = _
  rw [matrixEndpointExtend_apply_image, ContinuousLinearMap.comp_apply,
    sum_finalLabelCutOperator_apply _ _ (frequentVisitWeight_zero _) as]
  simp only [canonicalLabelInput_apply]
  apply Finset.sum_congr rfl
  intro gs hgs
  rw [← matrixKernelWords_length as gs hgs, gridFrequent_eq_wordCandidates_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  unfold frequentVisitWeight
  split <;> simp_all

/-- Pointwise full compressed scalar sum, retaining the exact count
of frequent trajectories for each ordered group word. -/
theorem frequentSummedVisitOperator_apply (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : PiLp 2 (fun _ : M => L2Group G))
    (i : M) (x : G) :
    summedVisitOperator B (frequentVisitWeight as.length) as ξ i x =
      ∑ gs ∈ matrixKernelWords as, (gridFrequent gs B).card *
        (∑ j, matrixKernelWordCoeff as gs i j * ξ j (gs.prod⁻¹ * x)) := by
  unfold summedVisitOperator
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : M => L2Group G) i)
    ((∑ gs ∈ matrixKernelWords as, (∑ D ∈ wordCandidates B gs,
      frequentVisitWeight as.length (wordVisitCount B gs D)) •
      matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod)) ξ)) x = _
  simp only [sum_apply, map_sum, PiLp.proj_apply, lp.coeFn_sum, Finset.sum_apply,
    smul_apply, PiLp.smul_apply, matrixTensorOperator_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, regularOperator_apply]
  apply Finset.sum_congr rfl
  intro gs hgs
  rw [← matrixKernelWords_length as gs hgs, gridFrequent_eq_wordCandidates_filter,
    Finset.card_filter]
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro D _
  simp [frequentVisitWeight]

theorem canonicalScalarBlock_apply_some (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G)
    (d : {D // D ∈ E}) :
    canonicalScalarBlock B E as ξ i (x, some d) = 0 := by
  unfold canonicalScalarBlock
  rw [ContinuousLinearMap.comp_apply]
  exact matrixEndpointExtend_apply_off_image _ _ _ _ (endpointSome_not_in_old_range E x d)

theorem canonicalScalarBlock_apply_none (B E : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (ξ : H E) (i : M) (x : G) :
    canonicalScalarBlock B E as ξ i (x, none) =
      ∑ gs ∈ matrixKernelWords as, (gridFrequent gs B).card *
        (∑ j, matrixKernelWordCoeff as gs i j * ξ j (gs.prod⁻¹ * x, none)) := by
  unfold canonicalScalarBlock
  rw [ContinuousLinearMap.comp_apply]
  change matrixEndpointExtend (oldEndpointEmbedding G {D // D ∈ E}) _
    i (oldEndpointEmbedding G {D // D ∈ E} x) = _
  rw [matrixEndpointExtend_apply_image, ContinuousLinearMap.comp_apply, frequentSummedVisitOperator_apply]
  simp only [matrixEndpointRestrict_apply, oldEndpointEmbedding_apply]

omit [Group G] in
@[simp] theorem oneEndpointEmbedding_apply {J : Type*} (d : J) (x : G) :
    oneEndpointEmbedding G d x = (x,d) := rfl

omit [Group G] [DecidableEq M] in
theorem matrixExtend_oneEndpoint_apply {J : Type*} (d e : J)
    (ξ : PiLp 2 (fun _ : M => L2Group G)) (i : M) (x : G) :
    matrixEndpointExtend (oneEndpointEmbedding G e) ξ i (x,d) =
      if d = e then ξ i x else 0 := by
  by_cases h : d = e
  · subst d
    exact (matrixEndpointExtend_apply_image (oneEndpointEmbedding G e) ξ i x).trans (if_pos rfl).symm
  · rw [if_neg h]
    apply matrixEndpointExtend_apply_off_image
    exact fun ⟨y, hy⟩ => h (congrArg (@Prod.snd G J) hy).symm

open scoped unitInterval in
/-- Real weights of the correction vector in both time regimes. -/
noncomputable def correctionCoordinate {J : Type*} (o special : J) (t : I) (d : J) : ℂ :=
  (if d = o then (trajectoryOldAmplitude t : ℂ) else 0) +
    (if d = special then (trajectoryNewAmplitude t : ℂ) else 0)

open scoped unitInterval in
theorem trajectoryVector_apply_correctionCoordinate {J : Type*} [DecidableEq J]
    (o special : J) (t : I) (d : J) :
    trajectoryVector o special t d = correctionCoordinate o special t d := by
  rw [trajectoryVector_amplitudes]
  simp only [correctionCoordinate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, trajectoryBasis,
    PiLp.single_apply]
  by_cases ho : d = o <;> by_cases hs : d = special <;>
    simp [ho, hs, eq_comm]

open scoped unitInterval in
theorem canonicalCorrectionBlock_apply {J : Type*} (B : Finset L)
    (as : List (Matrix M M (GroupAlgebra G))) (o special : J) (t : I)
    (ξ : PiLp 2 (fun _ : M => L2Group (G × J))) (i : M) (x : G) (d : J) :
    canonicalCorrectionBlock B as o special t ξ i (x,d) =
      correctionCoordinate o special t d *
        (∑ gs ∈ matrixKernelWords as, (1 - ((gridFrequent gs B).card : ℂ)) *
          (∑ j, matrixKernelWordCoeff as gs i j *
            ((trajectoryOldAmplitude t : ℂ) * ξ j (gs.prod⁻¹ * x,o) +
              (trajectoryNewAmplitude t : ℂ) * ξ j (gs.prod⁻¹ * x,special)))) := by
  unfold canonicalCorrectionBlock
  dsimp only
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, matrixExtend_oneEndpoint_apply]
  let V : PiLp 2 (fun _ : M => L2Group G) :=
    (trajectoryOldAmplitude t : ℂ) • matrixEndpointRestrict (oneEndpointEmbedding G o) ξ +
      (trajectoryNewAmplitude t : ℂ) • matrixEndpointRestrict (oneEndpointEmbedding G special) ξ
  have hv (j : M) (y : G) : V j y =
      (trajectoryOldAmplitude t : ℂ) * ξ j (y,o) +
        (trajectoryNewAmplitude t : ℂ) * ξ j (y,special) := rfl
  have h : (ordinaryMatrixChain as - summedVisitOperator B (frequentVisitWeight as.length) as) V i x =
      ∑ gs ∈ matrixKernelWords as, (1 - ((gridFrequent gs B).card : ℂ)) *
        (∑ j, matrixKernelWordCoeff as gs i j * V j (gs.prod⁻¹ * x)) := by
    simp only [sub_apply, PiLp.sub_apply, lp.coeFn_sub,
      Pi.sub_apply, ordinaryMatrixChain_apply, frequentSummedVisitOperator_apply,
      sub_mul, one_mul, Finset.sum_sub_distrib]
  simp only [hv] at h
  rw [← h]
  let z := (ordinaryMatrixChain as - summedVisitOperator B (frequentVisitWeight as.length) as) V i x
  change (trajectoryOldAmplitude t : ℂ) * (if d = o then z else 0) +
    (trajectoryNewAmplitude t : ℂ) * (if d = special then z else 0) =
    correctionCoordinate o special t d * z
  unfold correctionCoordinate
  split_ifs <;> ring

omit [Fintype M] [DecidableEq M] in
theorem trajectoryMatrixUnit_apply_eq {J : Type*} [Fintype J] [DecidableEq J]
    (d e i j : J) :
    trajectoryMatrixUnit d e i j = if i = d ∧ j = e then 1 else 0 := by
  simp only [trajectoryMatrixUnit, trajectoryOuter_apply, trajectoryBasis, PiLp.single_apply]
  split_ifs <;> simp_all

omit [DecidableEq M] in
/-- Evaluating the new coordinate of a matrix unit preserves the entire
old matrix row. -/
theorem sum_matrix_unit_row {J : Type*} [Fintype J] [DecidableEq J]
    (a : M → ℂ) (w : M → J → ℂ) (d e i : J) :
    (∑ kl : M × J, a kl.1 * trajectoryMatrixUnit d e i kl.2 * w kl.1 kl.2) =
      if i = d then ∑ k : M, a k * w k e else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  by_cases hi : i = d
  · simp only [trajectoryMatrixUnit_apply_eq, hi, true_and, if_true, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [trajectoryMatrixUnit_apply_eq, hi]

open scoped unitInterval in
theorem star_correctionCoordinate {J : Type*} (o special : J) (t : I) (d : J) :
    star (correctionCoordinate o special t d) = correctionCoordinate o special t d := by
  unfold correctionCoordinate
  split_ifs <;> simp

open scoped unitInterval in
omit [DecidableEq M] in
theorem sum_trajectoryCorrection_row {J : Type*} [Fintype J] [DecidableEq J]
    (a : M → ℂ) (w : M → J → ℂ) (o special i : J) (t : I) :
    (∑ kl : M × J, a kl.1 *
      trajectoryOuter (trajectoryVector o special t) (trajectoryVector o special t) i kl.2 *
      w kl.1 kl.2) =
      correctionCoordinate o special t i * (∑ k : M, a k *
        ((trajectoryOldAmplitude t : ℂ) * w k o + (trajectoryNewAmplitude t : ℂ) * w k special)) := by
  classical
  simp only [trajectoryOuter_apply, trajectoryVector_apply_correctionCoordinate,
    star_correctionCoordinate]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (a k * correctionCoordinate o special t i) *
        (∑ d : J, correctionCoordinate o special t d * w k d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      have hj :
          (∑ d : J, correctionCoordinate o special t d * w k d) =
          (trajectoryOldAmplitude t : ℂ) * w k o + (trajectoryNewAmplitude t : ℂ) * w k special := by
        simp [correctionCoordinate, add_mul, Finset.sum_add_distrib, ite_mul]
      rw [hj]
      ring

end BC4lean.SL3Z
