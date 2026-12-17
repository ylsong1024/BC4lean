import BC4lean.SL3ZCutRemoval
import BC4lean.SL3ZVisitTelescoping

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The bounded first and second difference masks in the cut argument -/

namespace BC4lean.SL3Z
open scoped BigOperators ENNReal Classical

variable {G L I : Type*} [Group G] [MulAction G L]

/-- Turn membership of a transported label into the Boolean visit function. -/
noncomputable def pathVisitFlag (B : Finset L) (gs : List G) (D : L) (i : ℕ) : Bool :=
  decide (cutTrajectory gs i D ∈ B)

theorem wordVisitCount_eq_intervalVisits (B : Finset L) (gs : List G) (D : L) :
    wordVisitCount B gs D = intervalVisits (pathVisitFlag B gs D) 0 (gs.length + 1) := by
  rw [wordVisitCount_eq_cutCount]
  unfold intervalVisits trajectoryVisits
  rw [Nat.Ico_zero_eq_range, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if cutTrajectory gs i D ∈ B then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pathVisitFlag, decide_eq_true_eq]

/-- First and second finite differences as functions of the full count. -/
def firstVisitDifference (f : ℕ → ℂ) (n : ℕ) : ℂ := f n - f (n - 1)

def secondVisitDifference (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n - f (n - 1) - f (n - 1) + f (n - 2)

theorem norm_firstVisitDifference_le (f : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (n : ℕ) :
    ‖firstVisitDifference f n‖ ≤ 2 * M := by
  unfold firstVisitDifference
  exact (norm_sub_le _ _).trans (by linarith [hM n, hM (n - 1)])

theorem norm_secondVisitDifference_le (f : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (n : ℕ) :
    ‖secondVisitDifference f n‖ ≤ 4 * M := by
  unfold secondVisitDifference
  calc
    _ ≤ ‖f n - f (n - 1) - f (n - 1)‖ + ‖f (n - 2)‖ := norm_add_le _ _
    _ ≤ (‖f n - f (n - 1)‖ + ‖f (n - 1)‖) + ‖f (n - 2)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith [norm_sub_le (f n) (f (n - 1)), hM n, hM (n - 1), hM (n - 2)]

/-- For a nontrivial segment with both endpoint labels in the cut set,
the mixed visit difference is the second difference of the full count. -/
theorem visitMixedDifference_eq_secondVisitDifference (B : Finset L) (gs : List G) (D : L)
    (hgs : 0 < gs.length) (hD : D ∈ B) (hEnd : cutTrajectory gs gs.length D ∈ B)
    (f : ℕ → ℂ) :
    visitMixedDifference (pathVisitFlag B gs D) f 0 gs.length =
      secondVisitDifference f (wordVisitCount B gs D) := by
  let b := pathVisitFlag B gs D
  let v := intervalVisits b (0 + 1) gs.length
  have hstart : b 0 = true := by simpa only [b, pathVisitFlag, decide_eq_true_eq,
    cutTrajectory_zero] using hD
  have hlast : b gs.length = true := by simpa only [b, pathVisitFlag, decide_eq_true_eq] using hEnd
  have hword : wordVisitCount B gs D = v + 2 := by
    rw [wordVisitCount_eq_intervalVisits]
    change intervalVisits b 0 (gs.length + 1) = v + 2
    unfold intervalVisits
    rw [Finset.sum_Ico_succ_top (Nat.zero_le gs.length),
      Finset.sum_eq_sum_Ico_succ_bot hgs]
    simp only [hstart, hlast, if_true]
    change (1 + v) + 1 = v + 2
    omega
  change visitMixedDifference b f 0 gs.length = _
  rw [visitMixedDifference_both_present b f 0 gs.length hgs hstart hlast, hword,
    secondVisitDifference]
  change f (v + 2) - f (v + 1) - f (v + 1) + f v =
    f (v + 2) - f (v + 2 - 1) - f (v + 2 - 1) + f (v + 2 - 2)
  rw [show v + 2 - 1 = v + 1 by omega, Nat.add_sub_cancel]

variable [Fintype I] [DecidableEq I]

omit [Group G] in
theorem matrixKernelWords_length (as : List (Matrix I I (GroupAlgebra G)))
    (gs : List G) (h : gs ∈ matrixKernelWords as) : gs.length = as.length := by
  induction as generalizing gs with
  | nil =>
    have hg : gs = [] := Finset.mem_singleton.mp h
    rw [hg]
    rfl
  | cons a as ih =>
    rw [matrixKernelWords] at h
    obtain ⟨⟨g, w⟩, hmem, rfl⟩ := Finset.mem_image.mp h
    simp only [List.length_cons, ih w (Finset.mem_product.mp hmem).2]

/-- Fourier mask with period two beyond the gap count, used for the
two-ended collapsed contribution in (5.7). -/
noncomputable def secondCutMask (n : ℕ) (f : ℕ → ℂ) (v : ZMod (n + 2)) : ℂ :=
  secondVisitDifference f v.val

theorem norm_secondCutMask_le (n : ℕ) (f : ℕ → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (v : ZMod (n + 2)) : ‖secondCutMask n f v‖ ≤ 4 * M :=
  norm_secondVisitDifference_le f M hM _

theorem secondCutMask_word (B : Finset L) (as : List (Matrix I I (GroupAlgebra G)))
    (gs : List G) (hgs : gs ∈ matrixKernelWords as) (D : L) (f : ℕ → ℂ) :
    secondCutMask as.length f (wordVisitCount B gs D : ZMod (as.length + 2)) =
      secondVisitDifference f (wordVisitCount B gs D) := by
  have hn := matrixKernelWords_length as gs hgs
  have hlt : wordVisitCount B gs D < as.length + 2 := by
    rw [← hn]
    exact (wordVisitCount_le B gs D).trans_lt (Nat.lt_succ_self _)
  rw [secondCutMask, ZMod.val_natCast_of_lt hlt]

/-- Norm bound for each two-ended collapsed segment with a second-difference
mask. The sum over cuts and the unchanged outside operators are separate. -/
theorem norm_doubleDifference_cutCompress_le [Nonempty L] (B : Finset L)
    (f : ℕ → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖cutCompress B B (matrixMaskKernelChain B (secondCutMask as.length f) as)‖ ≤
      (B.card : ℝ) * (((as.length + 2 : ℕ) : ℝ) * (4 * M)) * (as.map reducedMatrixNorm).prod := by
  exact norm_cutCompress_matrixMaskKernelChain_le B B _ (4 * M)
    (norm_secondCutMask_le _ f M hM) as

/-- For an initial hit, the difference telescoped from the left is the first
difference of the full count. -/
theorem initialCut_firstDifference (B : Finset L) (gs : List G) (D : L)
    (hD : D ∈ B) (f : ℕ → ℂ) :
    f (intervalVisits (pathVisitFlag B gs D) 0 (gs.length + 1)) -
      f (intervalVisits (pathVisitFlag B gs D) 1 (gs.length + 1)) =
      firstVisitDifference f (wordVisitCount B gs D) := by
  let b := pathVisitFlag B gs D
  let v := intervalVisits b 1 (gs.length + 1)
  have h : b 0 = true := by simpa only [b, pathVisitFlag, decide_eq_true_eq,
    cutTrajectory_zero] using hD
  have hword : intervalVisits b 0 (gs.length + 1) = v + 1 := by
    unfold intervalVisits
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos gs.length)]
    simp [h, v, intervalVisits, Nat.add_comm]
  change f (intervalVisits b 0 (gs.length + 1)) - f v = _
  rw [wordVisitCount_eq_intervalVisits, hword, firstVisitDifference, Nat.add_sub_cancel]

/-- For a final hit, the difference telescoped from the right is the same
first difference of the full count. -/
theorem finalCut_firstDifference (B : Finset L) (gs : List G) (D : L)
    (hD : cutTrajectory gs gs.length D ∈ B) (f : ℕ → ℂ) :
    f (intervalVisits (pathVisitFlag B gs D) 0 (gs.length + 1)) -
      f (intervalVisits (pathVisitFlag B gs D) 0 gs.length) =
      firstVisitDifference f (wordVisitCount B gs D) := by
  let b := pathVisitFlag B gs D
  let v := intervalVisits b 0 gs.length
  have h : b gs.length = true := by simpa only [b, pathVisitFlag, decide_eq_true_eq] using hD
  have hword : intervalVisits b 0 (gs.length + 1) = v + 1 := by
    unfold intervalVisits
    rw [Finset.sum_Ico_succ_top (Nat.zero_le gs.length)]
    simp [h, v, intervalVisits]
  change f (intervalVisits b 0 (gs.length + 1)) - f v = _
  rw [wordVisitCount_eq_intervalVisits, hword, firstVisitDifference, Nat.add_sub_cancel]

/-- The first-difference mask at a single collapsed end. -/
noncomputable def firstCutMask (n : ℕ) (f : ℕ → ℂ) (v : ZMod (n + 2)) : ℂ :=
  firstVisitDifference f v.val

theorem norm_firstCutMask_le (n : ℕ) (f : ℕ → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (v : ZMod (n + 2)) : ‖firstCutMask n f v‖ ≤ 2 * M :=
  norm_firstVisitDifference_le f M hM _

theorem firstCutMask_word (B : Finset L) (as : List (Matrix I I (GroupAlgebra G)))
    (gs : List G) (hgs : gs ∈ matrixKernelWords as) (D : L) (f : ℕ → ℂ) :
    firstCutMask as.length f (wordVisitCount B gs D : ZMod (as.length + 2)) =
      firstVisitDifference f (wordVisitCount B gs D) := by
  have hn := matrixKernelWords_length as gs hgs
  have hlt : wordVisitCount B gs D < as.length + 2 := by
    rw [← hn]
    exact (wordVisitCount_le B gs D).trans_lt (Nat.lt_succ_self _)
  rw [firstCutMask, ZMod.val_natCast_of_lt hlt]

theorem norm_initialDifference_cutRemove_le [Nonempty L] (B : Finset L)
    (f : ℕ → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖(matrixCutRemove B).comp (matrixMaskKernelChain B (firstCutMask as.length f) as)‖ ≤
      Real.sqrt (B.card : ℝ) * (((as.length + 2 : ℕ) : ℝ) * (2 * M)) *
        (as.map reducedMatrixNorm).prod :=
  norm_matrixCutRemove_mask_le B B _ (2 * M) (norm_firstCutMask_le _ f M hM) as

theorem norm_finalDifference_cutInsert_le [Nonempty L] (B : Finset L)
    (f : ℕ → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖(matrixMaskKernelChain B (firstCutMask as.length f) as).comp (matrixCutInsert B)‖ ≤
      (((as.length + 2 : ℕ) : ℝ) * (2 * M)) * (as.map reducedMatrixNorm).prod *
        Real.sqrt (B.card : ℝ) :=
  norm_matrixMask_cutInsert_le B B _ (2 * M) (norm_firstCutMask_le _ f M hM) as

end BC4lean.SL3Z
