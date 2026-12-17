import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Stopping the ordered lists at a prescribed weight, as in Section 4.2 -/

namespace BC4lean.SL3Z

open scoped BigOperators Classical

variable {A : Type*}

/-- Assigned total length, which is unrelated to length in the group after
multiplying the entries. -/
def wordWeight (m : A → ℕ) (u : List A) : ℕ := (u.map m).sum

@[simp] theorem wordWeight_nil (m : A → ℕ) : wordWeight m [] = 0 := rfl

@[simp] theorem wordWeight_append (m : A → ℕ) (u v : List A) :
    wordWeight m (u ++ v) = wordWeight m u + wordWeight m v := by
  simp [wordWeight]

@[simp] theorem wordWeight_singleton (m : A → ℕ) (a : A) : wordWeight m [a] = m a := by
  simp [wordWeight]

theorem length_le_wordWeight (m : A → ℕ) (hm : ∀ a, 0 < m a) (u : List A) :
    u.length ≤ wordWeight m u := by
  induction u with
  | nil => simp
  | cons a u ih =>
      simp only [List.length_cons, wordWeight, List.map_cons, List.sum_cons] at *
      have ha := hm a
      omega

/-- Finite set of all words strictly below the prescribed weight threshold. -/
noncomputable def shortWords [Fintype A] (m : A → ℕ) (N : ℕ) : Finset (List A) :=
  ((Finset.range N).biUnion fun n =>
    (Finset.univ : Finset (Fin n → A)).image List.ofFn).filter (fun w => wordWeight m w < N)

theorem mem_shortWords [Fintype A] (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) (w : List A) : w ∈ shortWords m N ↔ wordWeight m w < N := by
  simp only [shortWords, Finset.mem_filter]
  refine ⟨And.right, fun hw => ⟨?_, hw⟩⟩
  refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr
    ((length_le_wordWeight m hm w).trans_lt hw), ?_⟩
  exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

/-- A stopped right-extension crosses the threshold only at its last letter. -/
noncomputable def rightStopped [Fintype A] (m : A → ℕ) (N : ℕ) : Finset (List A × A) :=
  ((shortWords m N) ×ˢ (Finset.univ : Finset A)).filter
    (fun ua => N ≤ wordWeight m (ua.1 ++ [ua.2]))

theorem rightStopped_weight_bounds [Fintype A] (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N b : ℕ) (hb : ∀ a, m a ≤ b) (ua : List A × A) (h : ua ∈ rightStopped m N) :
    N ≤ wordWeight m (ua.1 ++ [ua.2]) ∧ wordWeight m (ua.1 ++ [ua.2]) < N + b := by
  have h' := Finset.mem_filter.mp h
  refine ⟨h'.2, ?_⟩
  have hu := (mem_shortWords m hm N ua.1).mp (Finset.mem_product.mp h'.1).1
  simpa only [wordWeight_append, wordWeight_singleton] using Nat.add_lt_add_of_lt_of_le hu (hb ua.2)

private def appendLetter (ua : List A × A) : List A := ua.1 ++ [ua.2]

private theorem injective_appendLetter : Function.Injective (appendLetter (A := A)) := by
  intro u v h
  apply Prod.ext
  · simpa only [appendLetter, List.dropLast_append, List.isEmpty_cons, Bool.false_eq_true,
      if_false, List.dropLast_singleton, List.append_nil] using congrArg List.dropLast h
  · simpa only [appendLetter, List.getLast?_concat, Option.some.injEq] using
      congrArg List.getLast? h

private noncomputable def earlyExtensions [Fintype A] (m : A → ℕ) (N : ℕ) :
    Finset (List A × A) :=
  (shortWords m N ×ˢ (Finset.univ : Finset A)).filter
    (fun ua => wordWeight m (appendLetter ua) < N)

private theorem image_earlyExtensions [Fintype A] (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) :
    (earlyExtensions m N).image appendLetter = (shortWords m N).erase [] := by
  ext w
  simp only [Finset.mem_erase, mem_shortWords m hm, Finset.mem_image]
  constructor
  · rintro ⟨ua, hua, rfl⟩
    refine ⟨by simp [appendLetter], (Finset.mem_filter.mp hua).2⟩
  · rintro ⟨hne, hw⟩
    have he : appendLetter (w.dropLast, w.getLast hne) = w := List.dropLast_append_getLast hne
    refine ⟨(w.dropLast, w.getLast hne), ?_, he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(mem_shortWords m hm N _).mpr ?_, Finset.mem_univ _⟩, ?_⟩
    · rw [← he, appendLetter, wordWeight_append, wordWeight_singleton] at hw
      omega
    · rw [he]
      exact hw

variable {R : Type*} [Ring R]

/-- Evaluate the list without identifying different factorizations. -/
def evaluateWord (x : A → R) (u : List A) : R := (u.map x).prod

@[simp] theorem evaluateWord_nil (x : A → R) : evaluateWord x [] = 1 := rfl

theorem evaluateWord_appendLetter (x : A → R) (ua : List A × A) :
    evaluateWord x (ua.1 ++ [ua.2]) = evaluateWord x ua.1 * x ua.2 := by
  simp [evaluateWord, List.prod_append]

/-- The geometric polynomial (H) before multiplication by (1-\sum x_i).
For the manuscript, substitute (x_i=-C_i), rather than merging equal products. -/
noncomputable def truncatedWordSum [Fintype A] (m : A → ℕ) (N : ℕ) (x : A → R) : R :=
  ∑ w ∈ shortWords m N, evaluateWord x w

/-- Right-sided cancellation in Section 4.2, exactly with the total assigned
length and the ordered list stop rule. -/
theorem truncatedWordSum_right_remainder [Fintype A] (m : A → ℕ)
    (hm : ∀ a, 0 < m a) (N : ℕ) (hN : 0 < N) (x : A → R) :
    1 - truncatedWordSum m N x * (1 - ∑ a, x a) =
      ∑ ua ∈ rightStopped m N, evaluateWord x (ua.1 ++ [ua.2]) := by
  let s := shortWords m N
  let H := truncatedWordSum m N x
  let F := fun ua : List A × A => evaluateWord x (appendLetter ua)
  have h₀ : [] ∈ s := (mem_shortWords m hm N []).mpr hN
  have hH : (∑ w ∈ s.erase [], evaluateWord x w) + 1 = H :=
    Finset.sum_erase_add s (evaluateWord x) h₀
  have hE : (∑ ua ∈ earlyExtensions m N, F ua) = ∑ w ∈ s.erase [], evaluateWord x w := by
    rw [← image_earlyExtensions m hm N, Finset.sum_image (injective_appendLetter.injOn)]
  have hprod : (∑ ua ∈ s ×ˢ (Finset.univ : Finset A), F ua) = H * ∑ a, x a := by
    rw [Finset.sum_product]
    change (∑ u ∈ s, ∑ a, evaluateWord x (u ++ [a])) =
      (∑ u ∈ s, evaluateWord x u) * ∑ a, x a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => evaluateWord_appendLetter x (u, a))
  have hsplit :
      (∑ ua ∈ rightStopped m N, F ua) + (∑ ua ∈ earlyExtensions m N, F ua) =
        H * ∑ a, x a := by
    rw [← hprod]
    have hh := Finset.sum_filter_add_sum_filter_not
      (s ×ˢ (Finset.univ : Finset A))
      (fun ua => N ≤ wordWeight m (appendLetter ua)) F
    have heq : ((s ×ˢ (Finset.univ : Finset A)).filter
        (fun ua => ¬N ≤ wordWeight m (appendLetter ua))) = earlyExtensions m N := by
      ext ua
      simp only [earlyExtensions, s, Finset.mem_filter, not_le]
    rw [heq] at hh
    exact hh
  change 1 - H * (1 - ∑ a, x a) = ∑ ua ∈ rightStopped m N, F ua
  rw [mul_sub, mul_one, ← hsplit, hE, ← hH]
  abel

private def prependLetter (ua : List A × A) : List A := ua.2 :: ua.1

private theorem injective_prependLetter : Function.Injective (prependLetter (A := A)) := by
  intro u v h
  have hh := List.cons.inj h
  exact Prod.ext hh.2 hh.1

private noncomputable def earlyLeftExtensions [Fintype A] (m : A → ℕ) (N : ℕ) :
    Finset (List A × A) :=
  (shortWords m N ×ˢ (Finset.univ : Finset A)).filter
    (fun ua => wordWeight m (prependLetter ua) < N)

/-- A stopped left-extension crosses the threshold when prepending its first letter. -/
noncomputable def leftStopped [Fintype A] (m : A → ℕ) (N : ℕ) : Finset (List A × A) :=
  ((shortWords m N) ×ˢ (Finset.univ : Finset A)).filter
    (fun ua => N ≤ wordWeight m (ua.2 :: ua.1))

theorem leftStopped_weight_bounds [Fintype A] (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N b : ℕ) (hb : ∀ a, m a ≤ b) (ua : List A × A) (h : ua ∈ leftStopped m N) :
    N ≤ wordWeight m (ua.2 :: ua.1) ∧ wordWeight m (ua.2 :: ua.1) < N + b := by
  have h' := Finset.mem_filter.mp h
  refine ⟨h'.2, ?_⟩
  have hu := (mem_shortWords m hm N ua.1).mp (Finset.mem_product.mp h'.1).1
  change m ua.2 + wordWeight m ua.1 < N + b
  rw [add_comm (m ua.2)]
  exact Nat.add_lt_add_of_lt_of_le hu (hb ua.2)

private theorem image_earlyLeftExtensions [Fintype A] (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) :
    (earlyLeftExtensions m N).image prependLetter = (shortWords m N).erase [] := by
  ext w
  simp only [Finset.mem_erase, mem_shortWords m hm, Finset.mem_image]
  constructor
  · rintro ⟨ua, hua, rfl⟩
    refine ⟨by simp [prependLetter], (Finset.mem_filter.mp hua).2⟩
  · rintro ⟨hne, hw⟩
    cases w with
    | nil => exact (hne rfl).elim
    | cons a u =>
      refine ⟨(u, a), Finset.mem_filter.mpr ⟨?_, hw⟩, rfl⟩
      refine Finset.mem_product.mpr ⟨(mem_shortWords m hm N _).mpr ?_, Finset.mem_univ _⟩
      change m a + wordWeight m u < N at hw
      change wordWeight m u < N
      omega

/-- Left-sided cancellation gives exactly the other stopped lists. -/
theorem truncatedWordSum_left_remainder [Fintype A] (m : A → ℕ)
    (hm : ∀ a, 0 < m a) (N : ℕ) (hN : 0 < N) (x : A → R) :
    1 - (1 - ∑ a, x a) * truncatedWordSum m N x =
      ∑ ua ∈ leftStopped m N, evaluateWord x (ua.2 :: ua.1) := by
  let s := shortWords m N
  let H := truncatedWordSum m N x
  let F := fun ua : List A × A => evaluateWord x (prependLetter ua)
  have h₀ : [] ∈ s := (mem_shortWords m hm N []).mpr hN
  have hH : (∑ w ∈ s.erase [], evaluateWord x w) + 1 = H :=
    Finset.sum_erase_add s (evaluateWord x) h₀
  have hE : (∑ ua ∈ earlyLeftExtensions m N, F ua) = ∑ w ∈ s.erase [], evaluateWord x w := by
    rw [← image_earlyLeftExtensions m hm N, Finset.sum_image (injective_prependLetter.injOn)]
  have hprod : (∑ ua ∈ s ×ˢ (Finset.univ : Finset A), F ua) = (∑ a, x a) * H := by
    rw [Finset.sum_product, Finset.sum_comm]
    change (∑ a, ∑ u ∈ s, x a * evaluateWord x u) =
      (∑ a, x a) * ∑ u ∈ s, evaluateWord x u
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  have hsplit :
      (∑ ua ∈ leftStopped m N, F ua) + (∑ ua ∈ earlyLeftExtensions m N, F ua) =
        (∑ a, x a) * H := by
    rw [← hprod]
    have hh := Finset.sum_filter_add_sum_filter_not
      (s ×ˢ (Finset.univ : Finset A))
      (fun ua => N ≤ wordWeight m (prependLetter ua)) F
    have heq : ((s ×ˢ (Finset.univ : Finset A)).filter
        (fun ua => ¬N ≤ wordWeight m (prependLetter ua))) = earlyLeftExtensions m N := by
      ext ua
      simp only [earlyLeftExtensions, s, Finset.mem_filter, not_le]
    rw [heq] at hh
    exact hh
  change 1 - (1 - ∑ a, x a) * H = ∑ ua ∈ leftStopped m N, F ua
  rw [sub_mul, one_mul, ← hsplit, hE, ← hH]
  abel

end BC4lean.SL3Z
