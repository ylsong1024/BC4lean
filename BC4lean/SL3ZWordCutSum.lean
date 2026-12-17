import BC4lean.SL3ZCollapsedSegmentOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Summing the cut contributions over trajectories of a word -/

namespace BC4lean.SL3Z

open scoped BigOperators Classical

variable {G L : Type*} [Group G] [MulAction G L]

/-- Starting labels whose path visits the retained set. -/
noncomputable def wordCandidates (B : Finset L) (gs : List G) : Finset L :=
  trajectoryCandidates (fun i : Fin (gs.length + 1) => cutTrajectory gs i.val) B

/-- Reindex a cut contribution by the actual label at that cut. -/
theorem sum_visitMixedDifference_reindex (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ gs.length) :
    (∑ D ∈ wordCandidates B gs,
      visitMixedDifference (pathVisitFlag B gs D) f j k) =
    ∑ d ∈ B, visitMixedDifference (pathVisitFlag B gs ((cutTrajectory gs j).symm d)) f j k := by
  let e : L ≃ L := cutTrajectory gs j
  have hm (D : L) : D ∈ B.map e.symm.toEmbedding ↔ e D ∈ B := by
    simp
  have hs : B.map e.symm.toEmbedding ⊆ wordCandidates B gs := by
    intro D hD
    apply (mem_trajectoryCandidates _ _ _).mpr
    exact ⟨⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩, (hm D).mp hD⟩
  have heq :
      (∑ D ∈ B.map e.symm.toEmbedding,
        visitMixedDifference (pathVisitFlag B gs D) f j k) =
      ∑ D ∈ wordCandidates B gs, visitMixedDifference (pathVisitFlag B gs D) f j k := by
    apply Finset.sum_subset hs
    intro D _ hn
    have hb : pathVisitFlag B gs D j = false := by
      exact decide_eq_false_iff_not.mpr (fun h => hn ((hm D).mpr h))
    rcases hjk.eq_or_lt with rfl | hlt
    · simp [visitMixedDifference_diagonal, h₀, hb]
    · exact visitMixedDifference_left_absent _ _ _ _ hlt hb
  rw [← heq, Finset.sum_map]
  rfl

/-- The diagonal has the same scalar weight at every cut, since each
transport is a bijection and the retained set is finite. -/
theorem sum_visitMixedDifference_diagonal (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) {j : ℕ} (hj : j ≤ gs.length) :
    (∑ D ∈ wordCandidates B gs,
      visitMixedDifference (pathVisitFlag B gs D) f j j) = (B.card : ℂ) * f 1 := by
  rw [sum_visitMixedDifference_reindex B gs f h₀ le_rfl hj]
  calc
    _ = ∑ _d ∈ B, f 1 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [visitMixedDifference_diagonal, h₀, pathVisitFlag, hd]
    _ = _ := by simp [nsmul_eq_mul]

/-- Exact finite double telescoping after summing over all candidate paths.
The inner sum is already indexed by the label at the first cut. -/
theorem sum_wordVisitCount_eq_cut_sums (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) :
    (∑ D ∈ wordCandidates B gs, f (wordVisitCount B gs D)) =
    ∑ k ∈ Finset.range (gs.length + 1), ∑ j ∈ Finset.range (k + 1), ∑ d ∈ B,
      visitMixedDifference (pathVisitFlag B gs ((cutTrajectory gs j).symm d)) f j k := by
  simp_rw [wordVisitCount_eq_intervalVisits, ← visit_double_telescoping _ f h₀]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact sum_visitMixedDifference_reindex B gs f h₀
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The off-diagonal term depends only on the intervening word, via the
two-ended second-difference mask. The diagonal has been summed explicitly. -/
theorem sum_wordVisitCount_eq_collapsed_weights (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) :
    (∑ D ∈ wordCandidates B gs, f (wordVisitCount B gs D)) =
      ((gs.length + 1 : ℕ) : ℂ) * ((B.card : ℂ) * f 1) +
      ∑ k ∈ Finset.range (gs.length + 1), ∑ j ∈ Finset.range k,
        let middle := (gs.drop j).take (k - j)
        wordCollapseWeight B B B (secondCutMask middle.length f) middle := by
  rw [sum_wordVisitCount_eq_cut_sums B gs f h₀, ← nsmul_eq_mul]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]
  have hd :
      (∑ k ∈ Finset.range (gs.length + 1),
        ∑ d ∈ B, visitMixedDifference
          (pathVisitFlag B gs ((cutTrajectory gs k).symm d)) f k k) =
        (gs.length + 1) • ((B.card : ℂ) * f 1) := by
    calc
      _ = ∑ _k ∈ Finset.range (gs.length + 1), ((B.card : ℂ) * f 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [← sum_visitMixedDifference_reindex B gs f h₀ le_rfl hk',
          sum_visitMixedDifference_diagonal B gs f h₀ hk']
      _ = _ := by simp
  rw [hd, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  have hk' : k ≤ gs.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hj' : j < k := Finset.mem_range.mp hj
  let pre := gs.take j
  let middle := (gs.drop j).take (k - j)
  let suf := (gs.drop j).drop (k - j)
  have hp : pre.length = j := by simp [pre, Nat.min_eq_left (hj'.le.trans hk')]
  have hm : middle.length = k - j := by simp [middle, Nat.min_eq_left (by omega : k - j ≤ gs.length - j)]
  have hpk : pre.length + middle.length = k := by omega
  have hg : pre ++ (middle ++ suf) = gs := by simp [pre, middle, suf]
  have he (d : L) : (cutTrajectory gs j).symm d = pre.prod • d := rfl
  simp only [he]
  have h := wordCollapseWeight_secondCutMask B pre middle suf (by omega) f
  rw [hg, hpk, hp] at h
  exact h.symm

/-- The prefix telescope, written as actual first-difference masks
supported at the cut at which the prefix ends. -/
theorem wordVisitCount_eq_prefix_cut_sum (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) (D : L) :
    f (wordVisitCount B gs D) =
      ∑ k ∈ Finset.range (gs.length + 1),
        if pathVisitFlag B gs D k then
          firstVisitDifference f (intervalVisits (pathVisitFlag B gs D) 0 (k + 1)) else 0 := by
  let b := pathVisitFlag B gs D
  have hs (n : ℕ) :
      (∑ k ∈ Finset.range n, if b k then
        firstVisitDifference f (intervalVisits b 0 (k + 1)) else 0) =
        f (intervalVisits b 0 n) := by
    induction n with
    | zero => simp [intervalVisits_empty, h₀]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h := Finset.sum_Ico_succ_top (f := fun i => if b i then (1 : ℕ) else 0)
        (Nat.zero_le n)
      change intervalVisits b 0 (n + 1) = intervalVisits b 0 n + _ at h
      cases hb : b n <;> simp [hb, h, firstVisitDifference]
  rw [wordVisitCount_eq_intervalVisits]
  exact (hs _).symm

/-- The suffix telescope, with each first-difference term supported at
the first cut of its suffix. -/
theorem wordVisitCount_eq_suffix_cut_sum (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) (D : L) :
    f (wordVisitCount B gs D) =
      ∑ j ∈ Finset.range (gs.length + 1),
        if pathVisitFlag B gs D j then
          firstVisitDifference f (intervalVisits (pathVisitFlag B gs D) j (gs.length + 1)) else 0 := by
  let b := pathVisitFlag B gs D
  let n := gs.length + 1
  have hs (j : ℕ) (hj : j < n) :
      intervalVisits b j n = (if b j then 1 else 0) + intervalVisits b (j + 1) n :=
    Finset.sum_eq_sum_Ico_succ_bot hj (fun i => if b i then 1 else 0)
  rw [wordVisitCount_eq_intervalVisits]
  change f (intervalVisits b 0 n) =
    ∑ j ∈ Finset.range n, if b j then firstVisitDifference f (intervalVisits b j n) else 0
  calc
    _ = ∑ j ∈ Finset.range n, (f (intervalVisits b j n) - f (intervalVisits b (j + 1) n)) := by
      calc
        _ = -(f (intervalVisits b n n) - f (intervalVisits b 0 n)) := by
          rw [intervalVisits_empty b le_rfl, h₀, zero_sub, neg_neg]
        _ = -(∑ j ∈ Finset.range n,
            (f (intervalVisits b (j + 1) n) - f (intervalVisits b j n))) := by
          exact congrArg Neg.neg (Finset.sum_range_sub (fun j => f (intervalVisits b j n)) n).symm
        _ = _ := by simp only [← Finset.sum_neg_distrib, neg_sub]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := hs j (Finset.mem_range.mp hj)
      cases hb : b j <;> simp [hb, h, firstVisitDifference]

/-- Local prefix lengths and labels for the first-difference column term. -/
theorem wordVisitCount_eq_prefix_local_sum (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) (D : L) :
    f (wordVisitCount B gs D) =
      ∑ k ∈ Finset.range (gs.length + 1),
        if ((gs.take k).prod)⁻¹ • D ∈ B then firstVisitDifference f (wordVisitCount B (gs.take k) D)
        else 0 := by
  rw [wordVisitCount_eq_prefix_cut_sum B gs f h₀ D]
  apply Finset.sum_congr rfl
  intro k hk
  have hkl : (gs.take k).length = k :=
    List.length_take |>.trans (Nat.min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have h := pathVisitFlag_segment_visits B [] (gs.take k) (gs.drop k) D 0 ((gs.take k).length + 1)
    le_rfl
  simp only [List.nil_append, List.take_append_drop, List.length_nil, zero_add, List.prod_nil,
    inv_one, one_smul] at h
  rw [← wordVisitCount_eq_intervalVisits, hkl] at h
  rw [h]
  simp only [pathVisitFlag, cutTrajectory, Equiv.coe_fn_mk]
  by_cases hx : ((gs.take k).prod)⁻¹ • D ∈ B <;> simp [hx]

/-- Local suffix lengths and labels for the first-difference row term. -/
theorem wordVisitCount_eq_suffix_local_sum (B : Finset L) (gs : List G)
    (f : ℕ → ℂ) (h₀ : f 0 = 0) (D : L) :
    f (wordVisitCount B gs D) =
      ∑ j ∈ Finset.range (gs.length + 1),
        let x := ((gs.take j).prod)⁻¹ • D
        if x ∈ B then firstVisitDifference f (wordVisitCount B (gs.drop j) x) else 0 := by
  rw [wordVisitCount_eq_suffix_cut_sum B gs f h₀ D]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjl : (gs.take j).length = j :=
    List.length_take |>.trans (Nat.min_eq_left hj')
  have he : j + ((gs.drop j).length + 1) = gs.length + 1 := by
    rw [List.length_drop]
    omega
  have h := pathVisitFlag_segment_visits B (gs.take j) (gs.drop j) [] D 0
    ((gs.drop j).length + 1) le_rfl
  simp only [List.append_nil, List.take_append_drop, hjl, add_zero, he] at h
  rw [← wordVisitCount_eq_intervalVisits] at h
  rw [h]
  simp only [pathVisitFlag, cutTrajectory, Equiv.coe_fn_mk]
  by_cases hx : ((gs.take j).prod)⁻¹ • D ∈ B <;> simp [hx]

end BC4lean.SL3Z
