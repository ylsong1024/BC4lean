import BC4lean.SL3ZCutOperatorSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # One retained endpoint and an ordinary exterior chain -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L I : Type*} [Group G] [MulAction G L] [Fintype I] [DecidableEq I]

/-- Retain the initial label. The ordinary suffix runs before the cut
insertion and the masked prefix in the regular representation. -/
noncomputable def initialLabelCutOperator (B : Finset L) (f : ℕ → ℂ)
    (pre suf : List (Matrix I I (GroupAlgebra G))) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L)) :=
  ((matrixMaskKernelChain B (firstCutMask pre.length f) pre).comp (matrixCutInsert B)).comp
    (ordinaryMatrixChain suf)

/-- Retain the final label. The masked suffix runs before the cut
contraction and the ordinary prefix. -/
noncomputable def finalLabelCutOperator (B : Finset L) (f : ℕ → ℂ)
    (pre suf : List (Matrix I I (GroupAlgebra G))) :
    PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  (ordinaryMatrixChain pre).comp
    ((matrixCutRemove B).comp (matrixMaskKernelChain B (firstCutMask suf.length f) suf))

theorem norm_initialLabelCutOperator_le [Nonempty L] (B : Finset L) (f : ℕ → ℂ)
    (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (pre suf : List (Matrix I I (GroupAlgebra G))) :
    ‖initialLabelCutOperator B f pre suf‖ ≤
      Real.sqrt (B.card : ℝ) * (((pre.length : ℝ) + 2) * (2 * M)) *
        ((pre ++ suf).map reducedMatrixNorm).prod := by
  unfold initialLabelCutOperator
  have hp := norm_finalDifference_cutInsert_le B f M hM pre
  have hs := norm_ordinaryMatrixChain_le suf
  have hP := (norm_nonneg _).trans hp
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hp hs (norm_nonneg _) hP).trans ?_)
  simp only [List.map_append, List.prod_append, Nat.cast_add, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem norm_finalLabelCutOperator_le [Nonempty L] (B : Finset L) (f : ℕ → ℂ)
    (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (pre suf : List (Matrix I I (GroupAlgebra G))) :
    ‖finalLabelCutOperator B f pre suf‖ ≤
      Real.sqrt (B.card : ℝ) * (((suf.length : ℝ) + 2) * (2 * M)) *
        ((pre ++ suf).map reducedMatrixNorm).prod := by
  unfold finalLabelCutOperator
  have hp := norm_ordinaryMatrixChain_le pre
  have hs := norm_initialDifference_cutRemove_le B f M hM suf
  have hP := (norm_nonneg _).trans hp
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hp hs (norm_nonneg _) hP).trans ?_)
  simp only [List.map_append, List.prod_append, Nat.cast_add, Nat.cast_ofNat]
  exact le_of_eq (by ring)

private theorem norm_one_cut_sum_le {A : Type*} [SeminormedAddCommGroup A]
    (T : ℕ → A) (n : ℕ) (C : ℝ) (h : ∀ j, ‖T j‖ ≤ C) :
    ‖∑ j ∈ Finset.range n, T j‖ ≤ (n : ℝ) * C := by
  refine (norm_sum_le (Finset.range n) T).trans ?_
  simpa [nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range n) (fun j _ => h j))

/-- The summed one-ended prefix operators have the required square-root
dependence on the number of retained cut labels. -/
theorem norm_sum_initialLabelCutOperator_le [Nonempty L] (B : Finset L) (f : ℕ → ℂ)
    (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (as : List (Matrix I I (GroupAlgebra G))) :
    ‖∑ j ∈ Finset.range (as.length + 1), initialLabelCutOperator B f (as.take j) (as.drop j)‖ ≤
      ((as.length : ℝ) + 1) * (Real.sqrt (B.card : ℝ) * (((as.length : ℝ) + 2) * (2 * M)) *
        (as.map reducedMatrixNorm).prod) := by
  have hcast : ((as.length + 1 : ℕ) : ℝ) = (as.length : ℝ) + 1 := by simp
  rw [← hcast]
  refine norm_one_cut_sum_le _ _ _ (fun j => ?_)
  have hj : ((as.take j).length : ℝ) + 2 ≤ (as.length : ℝ) + 2 := by
    gcongr
    rw [List.length_take]; exact Nat.min_le_right _ _
  have h := norm_initialLabelCutOperator_le B f M hM (as.take j) (as.drop j)
  rw [List.take_append_drop] at h
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hP : 0 ≤ (as.map reducedMatrixNorm).prod :=
    List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hj (by positivity)) (Real.sqrt_nonneg _)) hP)

/-- The mirror suffix sum has the same bound without any hypothesis
that the old factors are self-adjoint. -/
theorem norm_sum_finalLabelCutOperator_le [Nonempty L] (B : Finset L) (f : ℕ → ℂ)
    (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (as : List (Matrix I I (GroupAlgebra G))) :
    ‖∑ j ∈ Finset.range (as.length + 1), finalLabelCutOperator B f (as.take j) (as.drop j)‖ ≤
      ((as.length : ℝ) + 1) * (Real.sqrt (B.card : ℝ) * (((as.length : ℝ) + 2) * (2 * M)) *
        (as.map reducedMatrixNorm).prod) := by
  have hcast : ((as.length + 1 : ℕ) : ℝ) = (as.length : ℝ) + 1 := by simp
  rw [← hcast]
  refine norm_one_cut_sum_le _ _ _ (fun j => ?_)
  have hj : ((as.drop j).length : ℝ) + 2 ≤ (as.length : ℝ) + 2 := by
    gcongr
    rw [List.length_drop]; exact Nat.sub_le _ _
  have h := norm_finalLabelCutOperator_le B f M hM (as.take j) (as.drop j)
  rw [List.take_append_drop] at h
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hP : 0 ≤ (as.map reducedMatrixNorm).prod :=
    List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hj (by positivity)) (Real.sqrt_nonneg _)) hP)

/-- Pointwise expansion with the actual original matrix products.
The inserted cut label is the transported starting label. -/
theorem initialLabelCutOperator_apply (B : Finset L) (f : ℕ → ℂ)
    (pre suf : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (i : I) (x : G) (D : L) :
    initialLabelCutOperator B f pre suf ξ i (x, D) =
      ∑ u ∈ matrixKernelWords pre, ∑ v ∈ matrixKernelWords suf, ∑ j,
        (matrixKernelWordCoeff pre u * matrixKernelWordCoeff suf v) i j *
        (if u.prod⁻¹ • D ∈ B then
          firstVisitDifference f (wordVisitCount B u D) * ξ j ((u.prod * v.prod)⁻¹ * x) else 0) := by
  unfold initialLabelCutOperator
  rw [ContinuousLinearMap.comp_apply, matrixMask_cutInsert_apply]
  apply Finset.sum_congr rfl
  intro u hu
  rw [firstCutMask_word B pre u hu D f]
  by_cases hD : u.prod⁻¹ • D ∈ B
  · simp only [hD, if_true, ordinaryMatrixChain_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_inv_rev, mul_assoc]
    ring
  · simp [hD]

/-- A fixed prefix cut, now written on the same full support as the
undecomposed visit mask. -/
theorem initialLabelCutOperator_full_apply (B : Finset L) (f : ℕ → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) {k : ℕ} (hk : k ≤ as.length)
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (i : I) (x : G) (D : L) :
    initialLabelCutOperator B f (as.take k) (as.drop k) ξ i (x, D) =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j *
        (if ((gs.take k).prod)⁻¹ • D ∈ B then
          firstVisitDifference f (wordVisitCount B (gs.take k) D) * ξ j (gs.prod⁻¹ * x) else 0) := by
  let pre := as.take k
  let suf := as.drop k
  have ha : pre ++ suf = as := List.take_append_drop k as
  have hp : pre.length = k := by simp [pre, Nat.min_eq_left hk]
  change initialLabelCutOperator B f pre suf ξ i (x, D) = _
  rw [initialLabelCutOperator_apply, ← ha, sum_matrixKernelWords_append]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v _
  have hlen := matrixKernelWords_length pre u hu
  have ht : (u ++ v).take k = u := by rw [← hp, ← hlen, List.take_left]
  simp only [ht, matrixKernelWordCoeff_append _ _ _ _ hu, List.prod_append]

/-- Summing the prefix-cut operators recovers the full first-end visit
weight for every test vector and every initial label. -/
theorem sum_initialLabelCutOperator_apply (B : Finset L) (f : ℕ → ℂ) (h₀ : f 0 = 0)
    (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (i : I) (x : G) (D : L) :
    (∑ k ∈ Finset.range (as.length + 1),
      initialLabelCutOperator B f (as.take k) (as.drop k)) ξ i (x, D) =
    ∑ gs ∈ matrixKernelWords as, ∑ j,
      matrixKernelWordCoeff as gs i j *
        (f (wordVisitCount B gs D) * ξ j (gs.prod⁻¹ * x)) := by
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group (G × L)) i)
    ((∑ k ∈ Finset.range (as.length + 1),
      initialLabelCutOperator B f (as.take k) (as.drop k)) ξ)) (x,D) = _
  simp only [sum_apply, map_sum, PiLp.proj_apply, lp.coeFn_sum, Finset.sum_apply]
  calc
    _ = ∑ k ∈ Finset.range (as.length + 1), ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j *
        (if ((gs.take k).prod)⁻¹ • D ∈ B then
          firstVisitDifference f (wordVisitCount B (gs.take k) D) * ξ j (gs.prod⁻¹ * x) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact initialLabelCutOperator_full_apply B f as
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ξ i x D
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro gs hgs
      rw [← matrixKernelWords_length as gs hgs, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [wordVisitCount_eq_prefix_local_sum B gs f h₀ D, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hx : ((gs.take k).prod)⁻¹ • D ∈ B <;> simp [hx]

/-- Expansion for the mirror orientation. The moving cut label is
summed over the retained set, without converting the old coefficients
to absolute values. -/
theorem finalLabelCutOperator_apply (B : Finset L) (f : ℕ → ℂ)
    (pre suf : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) (i : I) (x : G) :
    finalLabelCutOperator B f pre suf ξ i x =
      ∑ u ∈ matrixKernelWords pre, ∑ v ∈ matrixKernelWords suf, ∑ D ∈ B, ∑ j,
        (matrixKernelWordCoeff pre u * matrixKernelWordCoeff suf v) i j *
        (firstVisitDifference f (wordVisitCount B v D) *
          ξ j ((u.prod * v.prod)⁻¹ * x, v.prod⁻¹ • D)) := by
  unfold finalLabelCutOperator
  rw [ContinuousLinearMap.comp_apply, ordinaryMatrixChain_apply]
  apply Finset.sum_congr rfl
  intro u _
  simp only [matrixCutRemove_mask_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,D]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro D _
  rw [firstCutMask_word B suf v hv D f, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_inv_rev, mul_assoc]

/-- Reindex the sum over a moving cut by full starting labels, omitting
the trajectories which do not visit at that cut. -/
theorem sum_wordCandidates_visited_cut {A : Type*} [AddCommMonoid A]
    (B : Finset L) (gs : List G) {k : ℕ} (hk : k ≤ gs.length) (w : L → A) :
    (∑ D ∈ wordCandidates B gs, if cutTrajectory gs k D ∈ B then w D else 0) =
      ∑ x ∈ B, w ((cutTrajectory gs k).symm x) := by
  let e : L ≃ L := cutTrajectory gs k
  have hm (D : L) : D ∈ B.map e.symm.toEmbedding ↔ e D ∈ B := by simp
  have hs : B.map e.symm.toEmbedding ⊆ wordCandidates B gs := by
    intro D hD
    apply (mem_trajectoryCandidates _ _ _).mpr
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (hm D).mp hD⟩
  calc
    _ = ∑ D ∈ B.map e.symm.toEmbedding, if e D ∈ B then w D else 0 := by
      symm
      apply Finset.sum_subset hs
      intro D _ hn
      exact if_neg (fun h => hn ((hm D).mpr h))
    _ = ∑ D ∈ B.map e.symm.toEmbedding, w D := by
      apply Finset.sum_congr rfl
      intro D hD
      exact if_pos ((hm D).mp hD)
    _ = _ := by rw [Finset.sum_map]; rfl

theorem finalLabelCutOperator_full_apply (B : Finset L) (f : ℕ → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) {k : ℕ} (hk : k ≤ as.length)
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) (i : I) (x : G) :
    finalLabelCutOperator B f (as.take k) (as.drop k) ξ i x =
      ∑ gs ∈ matrixKernelWords as, ∑ D ∈ wordCandidates B gs, ∑ j,
        let d := ((gs.take k).prod)⁻¹ • D
        matrixKernelWordCoeff as gs i j *
          (if d ∈ B then firstVisitDifference f (wordVisitCount B (gs.drop k) d) *
            ξ j (gs.prod⁻¹ * x, gs.prod⁻¹ • D) else 0) := by
  let pre := as.take k
  let suf := as.drop k
  have ha : pre ++ suf = as := List.take_append_drop k as
  have hp : pre.length = k := by simp [pre, Nat.min_eq_left hk]
  change finalLabelCutOperator B f pre suf ξ i x = _
  rw [finalLabelCutOperator_apply, ← ha, sum_matrixKernelWords_append]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  have hlen := matrixKernelWords_length pre u hu
  have hvlen := matrixKernelWords_length suf v hv
  have hkl : k ≤ (u ++ v).length := by simp [hlen, hp]
  have ht : (u ++ v).take k = u := by rw [← hp, ← hlen, List.take_left]
  have hd : (u ++ v).drop k = v := by rw [← hp, ← hlen, List.drop_left]
  let e : L ≃ L := cutTrajectory (u ++ v) k
  have he (D : L) : e D = u.prod⁻¹ • D := by
    change (((u ++ v).take k).prod)⁻¹ • D = _
    rw [ht]
  have hes (d : L) : e.symm d = u.prod • d := by
    change ((u ++ v).take k).prod • d = _
    rw [ht]
  simp only [ht, hd, matrixKernelWordCoeff_append _ _ _ _ hu, List.prod_append]
  let w (D : L) : ℂ := ∑ j,
    (matrixKernelWordCoeff pre u * matrixKernelWordCoeff suf v) i j *
      (firstVisitDifference f (wordVisitCount B v (u.prod⁻¹ • D)) *
        ξ j ((u.prod * v.prod)⁻¹ * x, (u.prod * v.prod)⁻¹ • D))
  have hsum (D : L) :
      (∑ j, (matrixKernelWordCoeff pre u * matrixKernelWordCoeff suf v) i j *
        (if u.prod⁻¹ • D ∈ B then
          firstVisitDifference f (wordVisitCount B v (u.prod⁻¹ • D)) *
            ξ j ((u.prod * v.prod)⁻¹ * x, (u.prod * v.prod)⁻¹ • D) else 0)) =
      if e D ∈ B then w D else 0 := by
    rw [he]
    by_cases h : u.prod⁻¹ • D ∈ B <;> simp [h, w]
  simp_rw [hsum]
  rw [sum_wordCandidates_visited_cut B (u ++ v) hkl w]
  apply Finset.sum_congr rfl
  intro d _
  change _ = w (e.symm d)
  simp only [w, hes, inv_smul_smul, mul_inv_rev, mul_smul]

/-- Summing the suffix-cut operators retains exactly the final label.
Every original starting label is counted once. -/
theorem sum_finalLabelCutOperator_apply (B : Finset L) (f : ℕ → ℂ) (h₀ : f 0 = 0)
    (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) (i : I) (x : G) :
    (∑ k ∈ Finset.range (as.length + 1),
      finalLabelCutOperator B f (as.take k) (as.drop k)) ξ i x =
    ∑ gs ∈ matrixKernelWords as, ∑ D ∈ wordCandidates B gs, ∑ j,
      matrixKernelWordCoeff as gs i j *
        (f (wordVisitCount B gs D) * ξ j (gs.prod⁻¹ * x, gs.prod⁻¹ • D)) := by
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group G) i)
    ((∑ k ∈ Finset.range (as.length + 1),
      finalLabelCutOperator B f (as.take k) (as.drop k)) ξ)) x = _
  simp only [sum_apply, map_sum, PiLp.proj_apply, lp.coeFn_sum, Finset.sum_apply]
  calc
    _ = ∑ k ∈ Finset.range (as.length + 1), ∑ gs ∈ matrixKernelWords as,
      ∑ D ∈ wordCandidates B gs, ∑ j,
        let d := ((gs.take k).prod)⁻¹ • D
        matrixKernelWordCoeff as gs i j *
        (if d ∈ B then firstVisitDifference f (wordVisitCount B (gs.drop k) d) *
          ξ j (gs.prod⁻¹ * x, gs.prod⁻¹ • D) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact finalLabelCutOperator_full_apply B f as
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ξ i x
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro gs hgs
      rw [← matrixKernelWords_length as gs hgs, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [wordVisitCount_eq_suffix_local_sum B gs f h₀ D, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hx : ((gs.take k).prod)⁻¹ • D ∈ B <;> simp [hx]

end BC4lean.SL3Z
