import BC4lean.SL3ZOneEndedOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Specialization to the manuscript's strict frequent-visit rule -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L : Type*} [Group G] [MulAction G L]

/-- The exact strict nine-tenths threshold, as a complex scalar mask. -/
noncomputable def frequentVisitWeight (q n : ℕ) : ℂ :=
  if 9 * (q + 1) < 10 * n then 1 else 0

@[simp] theorem frequentVisitWeight_zero (q : ℕ) : frequentVisitWeight q 0 = 0 := by
  simp [frequentVisitWeight]

theorem norm_frequentVisitWeight_le (q n : ℕ) : ‖frequentVisitWeight q n‖ ≤ 1 := by
  unfold frequentVisitWeight
  split <;> simp

theorem gridFrequent_eq_wordCandidates_filter (B : Finset L) (gs : List G) :
    gridFrequent gs B = (wordCandidates B gs).filter
      (fun D => 9 * (gs.length + 1) < 10 * wordVisitCount B gs D) := by
  simp [gridFrequent, frequentTrajectories, wordCandidates, wordVisitCount_eq_cutCount]

theorem frequentVisitWeight_eq_membership (B : Finset L) (gs : List G) (D : L) :
    frequentVisitWeight gs.length (wordVisitCount B gs D) =
      if D ∈ gridFrequent gs B then 1 else 0 := by
  have h : D ∈ gridFrequent gs B ↔
      9 * (gs.length + 1) < 10 * wordVisitCount B gs D := by
    simp [gridFrequent, mem_frequentTrajectories, wordVisitCount_eq_cutCount]
  by_cases hx : D ∈ gridFrequent gs B
  · simp [hx, frequentVisitWeight, h.mp hx]
  · have hh : ¬ 9 * (gs.length + 1) < 10 * wordVisitCount B gs D := fun ht => hx (h.mpr ht)
    simp only [frequentVisitWeight, if_neg hx, if_neg hh]

/-- For an arbitrary additive target, weighted summation over candidates
is exactly ordinary summation over the frequent trajectories. -/
theorem sum_wordCandidates_frequent_eq {A : Type*} [AddCommGroup A] [Module ℂ A]
    (B : Finset L) (gs : List G) (w : L → A) :
    (∑ D ∈ wordCandidates B gs,
      frequentVisitWeight gs.length (wordVisitCount B gs D) • w D) =
    ∑ D ∈ gridFrequent gs B, w D := by
  rw [gridFrequent_eq_wordCandidates_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  unfold frequentVisitWeight
  split <;> simp

/-- Numerical recombination for (5.6) once the four operator blocks have
been identified. We allow a factor four in the signed correction,
in addition to the single scalar-collapsed block. -/
theorem frequent_block_norm_budget (q b : ℕ) :
    let Q := (q : ℝ) + 2
    let B := (b : ℝ)
    Q + 2 * ((Q - 1) * (Real.sqrt B * (Q * 2))) +
      5 * (B * (Q - 1) * (1 + 4 * (Q - 1) * Q)) + 4 ≤
      100 * Q ^ 3 * (1 + B) := by
  dsimp
  let Q : ℝ := (q : ℝ) + 2
  let B : ℝ := b
  change Q + 2 * ((Q - 1) * (Real.sqrt B * (Q * 2))) +
      5 * (B * (Q - 1) * (1 + 4 * (Q - 1) * Q)) + 4 ≤
      100 * Q ^ 3 * (1 + B)
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hQ₀ : 0 ≤ Q := by linarith
  have hQ₁ : 0 ≤ Q - 1 := by linarith
  have hs : Real.sqrt B ≤ 1 + B := by
    nlinarith [Real.sq_sqrt hB, sq_nonneg (Real.sqrt B - 1)]
  have h1 : Q ≤ Q ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg Q)]
  have h2 : Q ^ 2 ≤ Q ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg Q)]
  have hsq : (Q - 1) * Q ≤ Q ^ 2 := by nlinarith
  have hcu : (Q - 1) * ((Q - 1) * Q) ≤ Q ^ 3 := by
    calc
      _ ≤ Q * (Q ^ 2) := mul_le_mul (by linarith) hsq (by positivity) hQ₀
      _ = _ := by ring
  have hh₁ : (Q - 1) * (Real.sqrt B * (Q * 2)) ≤ (1 + B) * (Q ^ 3 * 2) := by
    calc
      _ = Real.sqrt B * (((Q - 1) * Q) * 2) := by ring
      _ ≤ _ := mul_le_mul hs (mul_le_mul_of_nonneg_right (hsq.trans h2) (by norm_num))
        (by positivity) (by positivity)
  have hh₂ : B * (Q - 1) * (1 + 4 * (Q - 1) * Q) ≤ B * (5 * Q ^ 3) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    have hq' : Q - 1 ≤ Q ^ 3 := (by linarith : Q - 1 ≤ Q).trans h1
    linarith only [hq', hcu]
  have hBq : 0 ≤ B * Q ^ 3 := by positivity
  linarith only [hh₁, hh₂, h1, hQ, hBq]

end BC4lean.SL3Z
