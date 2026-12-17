import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Finite candidates and the number of frequent trajectories in Section 5 -/

namespace BC4lean.SL3Z

open scoped BigOperators Classical

variable {I X : Type*} [Fintype I]

/-- The number of cuts at which the transported starting label is in the set. -/
noncomputable def trajectoryVisits (σ : I → (X ≃ X)) (B : Finset X) (x : X) : ℕ :=
  ∑ i : I, if σ i x ∈ B then 1 else 0

/-- Every trajectory which visits at least once comes from this finite set. -/
noncomputable def trajectoryCandidates (σ : I → (X ≃ X)) (B : Finset X) : Finset X :=
  Finset.univ.biUnion (fun i => B.image (σ i).symm)

theorem mem_trajectoryCandidates (σ : I → (X ≃ X)) (B : Finset X) (x : X) :
    x ∈ trajectoryCandidates σ B ↔ ∃ i, σ i x ∈ B := by
  simp only [trajectoryCandidates, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨i, y, hy, rfl⟩
    exact ⟨i, by simpa only [Equiv.apply_symm_apply] using hy⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, σ i x, hi, (σ i).symm_apply_apply x⟩

/-- The manuscript's strict nine-tenths rule, with no real roundoff. -/
noncomputable def frequentTrajectories (σ : I → (X ≃ X)) (B : Finset X) : Finset X :=
  (trajectoryCandidates σ B).filter
    (fun x => 9 * Fintype.card I < 10 * trajectoryVisits σ B x)

theorem mem_frequentTrajectories (σ : I → (X ≃ X)) (B : Finset X) (x : X) :
    x ∈ frequentTrajectories σ B ↔ 9 * Fintype.card I < 10 * trajectoryVisits σ B x := by
  simp only [frequentTrajectories, Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  apply (mem_trajectoryCandidates σ B x).mpr
  by_contra! h
  have hz : trajectoryVisits σ B x = 0 := by
    simp [trajectoryVisits, h]
  omega

/-- The number of frequent trajectories is at most twice the number
of small-height labels. The bound is independent of the endpoint label set. -/
theorem card_frequentTrajectories_le [Nonempty I] (σ : I → (X ≃ X)) (B : Finset X) :
    (frequentTrajectories σ B).card ≤ 2 * B.card := by
  let s := frequentTrajectories σ B
  let q := Fintype.card I
  have hq : 0 < q := Fintype.card_pos
  have hvisit (x : X) (hx : x ∈ s) : q ≤ 2 * trajectoryVisits σ B x := by
    have h := (mem_frequentTrajectories σ B x).mp hx
    change 9 * q < 10 * trajectoryVisits σ B x at h
    omega
  have hcut (i : I) : (∑ x ∈ s, if σ i x ∈ B then 1 else 0) ≤ B.card := by
    let t := s.filter (fun x => σ i x ∈ B)
    have hsubset : t.image (σ i) ⊆ B := by
      rintro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    calc
      _ = t.card := by rw [← Finset.sum_filter]; simp [t]
      _ = (t.image (σ i)).card := (Finset.card_image_of_injective _ (σ i).injective).symm
      _ ≤ _ := Finset.card_le_card hsubset
  have htot : (∑ x ∈ s, trajectoryVisits σ B x) ≤ q * B.card := by
    simp only [trajectoryVisits]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => hcut i).trans_eq (by simp [q])
  have hcounts : s.card * q ≤ 2 * (∑ x ∈ s, trajectoryVisits σ B x) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _x ∈ s, q := by simp
      _ ≤ _ := Finset.sum_le_sum hvisit
  have hfinal : s.card * q ≤ (2 * B.card) * q := by
    exact hcounts.trans ((Nat.mul_le_mul_left 2 htot).trans_eq (by ac_rfl))
  exact Nat.le_of_mul_le_mul_right hfinal hq

end BC4lean.SL3Z
