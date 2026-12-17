import BC4lean.SL3ZStoppedWords
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Exact geometric norm bounds accompanying the stopped-word expansions -/

namespace BC4lean.SL3Z

open scoped Classical BigOperators

variable {A R : Type*} [Fintype A] [NormedRing R]

/-- Distinct ordered words of the same length have a total norm bounded by
the corresponding power of the sum of the single-letter norms. -/
theorem sum_evaluateWord_norm_of_fixed_length_le (x : A → R) (s : Finset (List A))
    (n : ℕ) (hn : 0 < n) (hs : ∀ w ∈ s, w.length = n) :
    ∑ w ∈ s, ‖evaluateWord x w‖ ≤ (∑ a, ‖x a‖) ^ n := by
  let t := (Finset.univ : Finset (Fin n → A)).image List.ofFn
  have hst : s ⊆ t := by
    intro w hw
    have hlen := hs w hw
    apply Finset.mem_image.mpr
    obtain rfl : n = w.length := hlen.symm
    exact ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [show t = (Finset.univ : Finset (Fin n → A)).image List.ofFn from rfl,
    Finset.sum_image List.ofFn_injective.injOn, Fintype.sum_pow]
  refine Finset.sum_le_sum fun f _ => ?_
  have hnon : (List.ofFn f).map x ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp only [List.length_map, List.length_ofFn, List.length_nil] at h'
    omega
  have hh := List.norm_prod_le' hnon
  simpa only [evaluateWord, List.map_map, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using hh

/-- A sum over any finite set of nonempty words is bounded by ε/(1−ε),
without a constant depending on the number of labels or the cutoff. -/
theorem sum_evaluateWord_norm_le_geometric (x : A → R) (s : Finset (List A))
    (hs : ∀ w ∈ s, w ≠ []) (hsmall : (∑ a, ‖x a‖) < 1) :
    (∑ w ∈ s, ‖evaluateWord x w‖) ≤ (∑ a, ‖x a‖) / (1 - ∑ a, ‖x a‖) := by
  let ε := ∑ a, ‖x a‖
  have hε : 0 ≤ ε := Finset.sum_nonneg fun a _ => norm_nonneg (x a)
  let len (w : List A) := w.length - 1
  let t := s.image len
  have hle : ∑ k ∈ t, ∑ w ∈ s with len w = k, ‖evaluateWord x w‖ ≤ ∑ k ∈ t, ε ^ (k + 1) := by
    apply Finset.sum_le_sum
    intro k _
    apply sum_evaluateWord_norm_of_fixed_length_le x _ (k + 1) (Nat.succ_pos k)
    intro w hw
    have hlen : 0 < w.length := List.length_pos_iff.mpr (hs w (Finset.mem_filter.mp hw).1)
    have hh : w.length - 1 = k := (Finset.mem_filter.mp hw).2
    omega
  have hfin : (∑ w ∈ s, ‖evaluateWord x w‖) ≤ ∑ k ∈ t, ε ^ (k + 1) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := len)
      (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩) (fun w => ‖evaluateWord x w‖)] at hle
    exact hle
  have hh : HasSum (fun k : ℕ => ε ^ (k + 1)) (ε / (1 - ε)) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hε hsmall).mul_left ε
  exact hfin.trans ((hh.summable.sum_le_tsum t (fun k _ => pow_nonneg hε _)).trans_eq hh.tsum_eq)

/-- The full truncated geometric polynomial differs from one by at most the
same geometric bound, using the empty word on the nose. -/
theorem norm_truncatedWordSum_sub_one_le (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) (hN : 0 < N) (x : A → R) (hsmall : (∑ a, ‖x a‖) < 1) :
    ‖truncatedWordSum m N x - 1‖ ≤ (∑ a, ‖x a‖) / (1 - ∑ a, ‖x a‖) := by
  let s := shortWords m N
  have h₀ : [] ∈ s := (mem_shortWords m hm N []).mpr hN
  have h : (∑ w ∈ s.erase [], evaluateWord x w) + 1 = truncatedWordSum m N x :=
    Finset.sum_erase_add s (evaluateWord x) h₀
  rw [← h, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (sum_evaluateWord_norm_le_geometric x _
    (fun w hw => (Finset.mem_erase.mp hw).1) hsmall)

private theorem norm_sum_words_of_injective {Y : Type*} (x : A → R) (s : Finset Y)
    (f : Y → List A) (hf : Function.Injective f) (hn : ∀ y ∈ s, f y ≠ [])
    (hsmall : (∑ a, ‖x a‖) < 1) :
    ‖∑ y ∈ s, evaluateWord x (f y)‖ ≤ (∑ a, ‖x a‖) / (1 - ∑ a, ‖x a‖) := by
  rw [← Finset.sum_image hf.injOn]
  exact (norm_sum_le _ _).trans (sum_evaluateWord_norm_le_geometric x _
    (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact hn y hy) hsmall)

/-- Quantitative right remainder bound for (D=1-HK). -/
theorem norm_truncatedWordSum_right_remainder_le (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) (hN : 0 < N) (x : A → R) (hsmall : (∑ a, ‖x a‖) < 1) :
    ‖1 - truncatedWordSum m N x * (1 - ∑ a, x a)‖ ≤
      (∑ a, ‖x a‖) / (1 - ∑ a, ‖x a‖) := by
  rw [truncatedWordSum_right_remainder m hm N hN x]
  refine norm_sum_words_of_injective x _ (fun ua : List A × A => ua.1 ++ [ua.2])
    (fun u v h => ?_) (fun y _ => by simp) hsmall
  apply Prod.ext
  · simpa only [List.dropLast_append, List.isEmpty_cons, Bool.false_eq_true,
      if_false, List.dropLast_singleton, List.append_nil] using congrArg List.dropLast h
  · simpa only [List.getLast?_concat, Option.some.injEq] using congrArg List.getLast? h

/-- Quantitative left remainder bound for (R=1-KH). -/
theorem norm_truncatedWordSum_left_remainder_le (m : A → ℕ) (hm : ∀ a, 0 < m a)
    (N : ℕ) (hN : 0 < N) (x : A → R) (hsmall : (∑ a, ‖x a‖) < 1) :
    ‖1 - (1 - ∑ a, x a) * truncatedWordSum m N x‖ ≤
      (∑ a, ‖x a‖) / (1 - ∑ a, ‖x a‖) := by
  rw [truncatedWordSum_left_remainder m hm N hN x]
  refine norm_sum_words_of_injective x _ (fun ua : List A × A => ua.2 :: ua.1)
    (fun u v h => ?_) (fun y _ => by simp) hsmall
  have hh := List.cons.inj h
  exact Prod.ext hh.2 hh.1

end BC4lean.SL3Z
