import BC4lean.SL3ZWordCutSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The ordinary operator recovered at each pair of distinct cuts -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L I : Type*} [Group G] [MulAction G L] [Fintype I] [DecidableEq I]

/-- A fixed word-sum term of the off-diagonal part agrees exactly with
the actual operator with one collapsed middle segment. -/
theorem sum_collapsed_weight_eq_segmentOperator (B : Finset L) (f : ℕ → ℂ)
    (pre middle suf : List (Matrix I I (GroupAlgebra G))) :
    (∑ gs ∈ matrixKernelWords (pre ++ (middle ++ suf)),
      let v := (gs.drop pre.length).take middle.length
      matrixTensorOperator (matrixKernelWordCoeff (pre ++ (middle ++ suf)) gs)
        (wordCollapseWeight B B B (secondCutMask v.length f) v • regularOperator gs.prod)) =
      collapsedSegmentOperator B B B (secondCutMask middle.length f) pre middle suf := by
  rw [collapsedSegmentOperator_expansion, sum_matrixKernelWords_append]
  apply Finset.sum_congr rfl
  intro u hu
  rw [sum_matrixKernelWords_append]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  have hlu := matrixKernelWords_length pre u hu
  have hlv := matrixKernelWords_length middle v hv
  have ht : ((u ++ (v ++ w)).drop pre.length).take middle.length = v := by
    rw [← hlu, List.drop_left, ← hlv, List.take_left]
  generalize ((u ++ (v ++ w)).drop pre.length).take middle.length = vs at ht ⊢
  subst vs
  simp only [matrixKernelWordCoeff_append _ _ _ _ hu,
    matrixKernelWordCoeff_append _ _ _ _ hv, List.prod_append]
  exact congrArg (fun n : ℕ =>
    matrixTensorOperator
      (matrixKernelWordCoeff pre u * (matrixKernelWordCoeff middle v * matrixKernelWordCoeff suf w))
      (wordCollapseWeight B B B (secondCutMask n f) v •
        regularOperator (u.prod * (v.prod * w.prod)))) hlv

omit [Group G] in
private theorem matrixTensorOperator_smul_aux (A : Matrix I I ℂ) (c : ℂ)
    (T : L2Group G →L[ℂ] L2Group G) :
    matrixTensorOperator A (c • T) = c • matrixTensorOperator A T := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp only [smul_apply, PiLp.smul_apply, matrixTensorOperator_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => smul_comm (A i j) c (T (ξ j)))

/-- Actual sum of the original matrix coefficients with the scalar weight
obtained by summing a function of the number of visits over all starts. -/
noncomputable def summedVisitOperator (B : Finset L) (f : ℕ → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  ∑ gs ∈ matrixKernelWords as,
    (∑ D ∈ wordCandidates B gs, f (wordVisitCount B gs D)) •
      matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod)

/-- The operator contribution of the cuts at positions j and k. -/
noncomputable def betweenCutsOperator (B : Finset L) (f : ℕ → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) (j k : ℕ) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  let middle := (as.drop j).take (k - j)
  collapsedSegmentOperator B B B (secondCutMask middle.length f)
    (as.take j) middle ((as.drop j).drop (k - j))

theorem betweenCutsOperator_expansion (B : Finset L) (f : ℕ → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ as.length) :
    betweenCutsOperator B f as j k =
      ∑ gs ∈ matrixKernelWords as,
        let v := (gs.drop j).take (k - j)
        wordCollapseWeight B B B (secondCutMask v.length f) v •
          matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod) := by
  let pre := as.take j
  let middle := (as.drop j).take (k - j)
  let suf := (as.drop j).drop (k - j)
  have hg : pre ++ (middle ++ suf) = as := by simp [pre, middle, suf]
  have hp : pre.length = j := by simp [pre, Nat.min_eq_left (hjk.trans hk)]
  have hm : middle.length = k - j := by simp [middle, Nat.min_eq_left (by omega : k - j ≤ as.length - j)]
  change collapsedSegmentOperator B B B (secondCutMask middle.length f) pre middle suf = _
  rw [← sum_collapsed_weight_eq_segmentOperator, hg, hp]
  generalize middle.length = n at hm ⊢
  subst n
  simp only [matrixTensorOperator_smul_aux]

private theorem sum_two_level_smul {A : Type*} [AddCommGroup A] [Module ℂ A]
    (c : ℂ) (n : ℕ) (w : ℕ → ℕ → ℂ) (T : A) :
    (c + ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, w k j) • T =
      c • T + ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, w k j • T := by
  rw [add_smul, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_smul]

/-- Exact summed operator identity for the diagonal and all two-ended terms. -/
theorem summedVisitOperator_eq_cut_operators (B : Finset L) (f : ℕ → ℂ) (h₀ : f 0 = 0)
    (as : List (Matrix I I (GroupAlgebra G))) :
    summedVisitOperator B f as =
      (((as.length + 1 : ℕ) : ℂ) * ((B.card : ℂ) * f 1)) • ordinaryMatrixChain as +
      ∑ k ∈ Finset.range (as.length + 1), ∑ j ∈ Finset.range k, betweenCutsOperator B f as j k := by
  unfold summedVisitOperator
  calc
    _ = ∑ gs ∈ matrixKernelWords as,
      ((((as.length + 1 : ℕ) : ℂ) * ((B.card : ℂ) * f 1)) +
      ∑ k ∈ Finset.range (as.length + 1), ∑ j ∈ Finset.range k,
        let v := (gs.drop j).take (k - j)
        wordCollapseWeight B B B (secondCutMask v.length f) v) •
          matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod) := by
      apply Finset.sum_congr rfl
      intro gs hgs
      rw [sum_wordVisitCount_eq_collapsed_weights B gs f h₀, matrixKernelWords_length as gs hgs]
    _ = ∑ gs ∈ matrixKernelWords as,
      ((((as.length + 1 : ℕ) : ℂ) * ((B.card : ℂ) * f 1)) •
        matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod) +
      ∑ k ∈ Finset.range (as.length + 1), ∑ j ∈ Finset.range k,
        let v := (gs.drop j).take (k - j)
        wordCollapseWeight B B B (secondCutMask v.length f) v •
          matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod)) := by
      apply Finset.sum_congr rfl
      intro gs _
      exact sum_two_level_smul _ _ (fun k j =>
        let v := (gs.drop j).take (k - j)
        wordCollapseWeight B B B (secondCutMask v.length f) v)
        (matrixTensorOperator (matrixKernelWordCoeff as gs) (regularOperator gs.prod))
    _ = _ := by
      rw [Finset.sum_add_distrib, ordinaryMatrixChain_expansion, Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      exact (betweenCutsOperator_expansion B f as (Nat.le_of_lt (Finset.mem_range.mp hj))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).symm

/-- Uniform cubic bound for the full two-ended scalar visit contribution,
including its diagonal. It is independent of the total label space. -/
theorem norm_summedVisitOperator_le [Nonempty L] (B : Finset L) (f : ℕ → ℂ)
    (h₀ : f 0 = 0) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖summedVisitOperator B f as‖ ≤
      (B.card : ℝ) * M * ((as.length : ℝ) + 1) *
        (1 + 4 * ((as.length : ℝ) + 1) * ((as.length : ℝ) + 2)) *
        (as.map reducedMatrixNorm).prod := by
  let P := (as.map reducedMatrixNorm).prod
  let q : ℝ := as.length
  let d : ℝ := B.card
  let C := d * ((q + 2) * (4 * M)) * P
  have hP : 0 ≤ P :=
    List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  have hM' : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (j k : ℕ) : ‖betweenCutsOperator B f as j k‖ ≤ C := by
    let pre := as.take j
    let mid := (as.drop j).take (k - j)
    let suf := (as.drop j).drop (k - j)
    have hcat : pre ++ mid ++ suf = as := by
      rw [List.append_assoc]
      simp [pre, mid, suf]
    have hlen : mid.length ≤ as.length := by
      simp only [mid, List.length_take, List.length_drop]
      omega
    have hml : (mid.length : ℝ) + 2 ≤ q + 2 :=
      add_le_add_left (Nat.cast_le.mpr hlen) 2
    have h := norm_collapsedSegmentOperator_le B B (secondCutMask mid.length f)
      (4 * M) (norm_secondCutMask_le _ f M hM) pre mid suf
    change ‖collapsedSegmentOperator B B B (secondCutMask mid.length f) pre mid suf‖ ≤ _
    rw [hcat, Nat.cast_add, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hml (by positivity)) hd) hP)
  have hsum : ‖∑ k ∈ Finset.range (as.length + 1), ∑ j ∈ Finset.range k,
      betweenCutsOperator B f as j k‖ ≤ (q + 1) * (q + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (as.length + 1), (q + 1) * C := by
        apply Finset.sum_le_sum
        intro k hk
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hterm j k)).trans ?_)
        have hkq : (k : ℝ) ≤ q + 1 := by
          dsimp [q]
          exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hk) : k ≤ as.length + 1)
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hkq hC
      _ = _ := by simp [q, nsmul_eq_mul, mul_assoc]
  have hdiag :
      ‖(((as.length + 1 : ℕ) : ℂ) * ((B.card : ℂ) * f 1)) • ordinaryMatrixChain as‖ ≤
        (q + 1) * (d * M) * P := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM 1) hd)
      (by positivity)) (norm_ordinaryMatrixChain_le as) (norm_nonneg _) (by positivity)
  rw [summedVisitOperator_eq_cut_operators B f h₀]
  calc
    _ ≤ (q + 1) * (d * M) * P + (q + 1) * (q + 1) * C :=
      (norm_add_le _ _).trans (add_le_add hdiag hsum)
    _ = _ := by dsimp [C, q, d, P]; ring

end BC4lean.SL3Z
