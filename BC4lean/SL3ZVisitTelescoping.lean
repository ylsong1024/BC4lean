import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Group.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # The two-ended finite visit-count telescoping in (5.7) -/

namespace BC4lean.SL3Z

open scoped BigOperators

variable {B : Type*} [AddCommGroup B]

private theorem discrete_telescope (f : ℕ → B) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f j - f (j + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- Indices denote half-open intervals. This avoids a subtraction at zero
in the second endpoint, and is the same mixed difference as (5.7). -/
def intervalMixedDifference (F : ℕ → ℕ → B) (j k : ℕ) : B :=
  (F j (k + 1) - F (j + 1) (k + 1)) - (F j k - F (j + 1) k)

/-- The double telescoping identity, for arbitrary weights on intervals
which vanish on the empty and reversed intervals. -/
theorem interval_double_telescoping (F : ℕ → ℕ → B) (h₀ : ∀ j k, k ≤ j → F j k = 0)
    (n : ℕ) : (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
      intervalMixedDifference F j k) = F 0 n := by
  have hsum (k : ℕ) :
      ∑ j ∈ Finset.range (k + 1), intervalMixedDifference F j k =
        F 0 (k + 1) - F 0 k := by
    unfold intervalMixedDifference
    rw [Finset.sum_sub_distrib, discrete_telescope (fun j => F j (k + 1)),
      discrete_telescope (fun j => F j k), h₀ (k + 1) (k + 1) le_rfl,
      h₀ (k + 1) k (Nat.le_succ k), sub_zero, sub_zero]
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using (h₀ 0 0 le_rfl).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hsum]
    abel

/-- Number of visits to the selected set at cuts in a half-open interval. -/
def intervalVisits (b : ℕ → Bool) (j k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico j k, if b i then 1 else 0

theorem intervalVisits_empty (b : ℕ → Bool) {j k : ℕ} (h : k ≤ j) :
    intervalVisits b j k = 0 := by
  simp [intervalVisits, Finset.Ico_eq_empty (not_lt.mpr h)]

/-- Apply the mixed difference to a scalar or operator-valued function of the count. -/
def visitMixedDifference (b : ℕ → Bool) (f : ℕ → B) (j k : ℕ) : B :=
  intervalMixedDifference (fun a c => f (intervalVisits b a c)) j k

theorem visit_double_telescoping (b : ℕ → Bool) (f : ℕ → B) (h : f 0 = 0) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), visitMixedDifference b f j k) =
      f (intervalVisits b 0 n) := by
  apply interval_double_telescoping
  intro j k hle
  rw [intervalVisits_empty b hle, h]

/-- The off-diagonal term vanishes if the left cut does not visit the set. -/
theorem visitMixedDifference_left_absent (b : ℕ → Bool) (f : ℕ → B) (j k : ℕ)
    (hjk : j < k) (hb : b j = false) : visitMixedDifference b f j k = 0 := by
  have hleft (t : ℕ) (ht : j < t) : intervalVisits b j t = intervalVisits b (j + 1) t := by
    unfold intervalVisits
    rw [Finset.sum_eq_sum_Ico_succ_bot ht]
    simp [hb]
  simp only [visitMixedDifference, intervalMixedDifference, hleft (k + 1) (Nat.lt_succ_of_lt hjk),
    hleft k hjk, sub_self]

/-- The off-diagonal term vanishes if the right cut does not visit the set. -/
theorem visitMixedDifference_right_absent (b : ℕ → Bool) (f : ℕ → B) (j k : ℕ)
    (hjk : j < k) (hb : b k = false) : visitMixedDifference b f j k = 0 := by
  have hright (t : ℕ) (ht : t ≤ k) : intervalVisits b t (k + 1) = intervalVisits b t k := by
    unfold intervalVisits
    rw [Finset.sum_Ico_succ_top ht]
    simp [hb]
  simp only [visitMixedDifference, intervalMixedDifference, hright j hjk.le,
    hright (j + 1) hjk, sub_self]

/-- A diagonal contribution is just the singleton visit, as in the text after (5.7). -/
theorem visitMixedDifference_diagonal (b : ℕ → Bool) (f : ℕ → B) (h : f 0 = 0) (j : ℕ) :
    visitMixedDifference b f j j = f (if b j then 1 else 0) := by
  simp only [visitMixedDifference, intervalMixedDifference, intervalVisits_empty b (le_rfl : j ≤ j),
    intervalVisits_empty b (le_rfl : j + 1 ≤ j + 1), intervalVisits_empty b (Nat.le_succ j),
    h, sub_zero, sub_self]
  unfold intervalVisits
  rw [Finset.sum_Ico_succ_top le_rfl]
  simp

/-- When both cuts are retained, the off-diagonal term is the second finite
difference in the intervening visit count. -/
theorem visitMixedDifference_both_present (b : ℕ → Bool) (f : ℕ → B) (j k : ℕ)
    (hjk : j < k) (hj : b j = true) (hk : b k = true) :
    let v := intervalVisits b (j + 1) k
    visitMixedDifference b f j k = f (v + 2) - f (v + 1) - f (v + 1) + f v := by
  let v := intervalVisits b (j + 1) k
  have hleft : intervalVisits b j k = v + 1 := by
    unfold intervalVisits
    rw [Finset.sum_eq_sum_Ico_succ_bot hjk]
    simp [hj, v, intervalVisits, Nat.add_comm]
  have hright : intervalVisits b (j + 1) (k + 1) = v + 1 := by
    unfold intervalVisits
    rw [Finset.sum_Ico_succ_top hjk]
    simp [hk, v, intervalVisits]
  have hboth : intervalVisits b j (k + 1) = v + 2 := by
    unfold intervalVisits
    rw [Finset.sum_Ico_succ_top hjk.le]
    change intervalVisits b j k + (if b k then 1 else 0) = v + 2
    simp [hk, hleft]
  change visitMixedDifference b f j k = _
  rw [visitMixedDifference, intervalMixedDifference, hboth, hleft, hright]
  abel

/-- The absolute norm bound by four times the size of the visit-count function.
This is the combinatorial estimate, not the operator bound (5.6). -/
theorem norm_visitMixedDifference_le {C : Type*} [NormedAddCommGroup C]
    (b : ℕ → Bool) (f : ℕ → C) (M : ℝ) (hM : ∀ n, ‖f n‖ ≤ M) (j k : ℕ) :
    ‖visitMixedDifference b f j k‖ ≤ 4 * M := by
  unfold visitMixedDifference intervalMixedDifference
  calc
    _ ≤ ‖f (intervalVisits b j (k + 1)) - f (intervalVisits b (j + 1) (k + 1))‖ +
        ‖f (intervalVisits b j k) - f (intervalVisits b (j + 1) k)‖ := norm_sub_le _ _
    _ ≤ (M + M) + (M + M) := by
      apply add_le_add
      · exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
      · exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    _ = _ := by ring

end BC4lean.SL3Z
