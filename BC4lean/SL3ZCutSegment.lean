import BC4lean.SL3ZCutDifferenceMask

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # A telescoped cut term depends on its own ordered middle segment -/

namespace BC4lean.SL3Z

open scoped BigOperators Classical

variable {G L I : Type*} [Group G] [MulAction G L]

/-- Translation of the visit count to new local cut coordinates. -/
theorem intervalVisits_shift (b : ℕ → Bool) (a j k : ℕ) :
    intervalVisits b (a + j) (a + k) = intervalVisits (fun n => b (a + n)) j k := by
  unfold intervalVisits
  rw [Nat.add_comm a j, Nat.add_comm a k,
    ← Finset.sum_Ico_add (fun i => if b i then (1 : ℕ) else 0) j k a]

/-- A pre transports the initial label to the start of the middle segment.
The suf is invisible at cuts up to and including the end of the segment. -/
theorem cutTrajectory_append_segment (pre middle suf : List G) (i : ℕ)
    (hi : i ≤ middle.length) (d : L) :
    cutTrajectory (pre ++ (middle ++ suf)) (pre.length + i) d =
      cutTrajectory middle i (pre.prod⁻¹ • d) := by
  change (((pre ++ (middle ++ suf)).take (pre.length + i)).prod)⁻¹ • d =
    ((middle.take i).prod)⁻¹ • (pre.prod⁻¹ • d)
  rw [List.take_length_add_append, List.take_append_of_le_length hi, List.prod_append,
    mul_inv_rev, mul_smul]

/-- The exact group word of the middle segment and the label at its left cut
determine all counts on local half-open subintervals of that segment. -/
theorem pathVisitFlag_segment_visits (B : Finset L) (pre middle suf : List G)
    (d : L) (j k : ℕ) (hk : k ≤ middle.length + 1) :
    intervalVisits (pathVisitFlag B (pre ++ (middle ++ suf)) d)
      (pre.length + j) (pre.length + k) =
        intervalVisits (pathVisitFlag B middle (pre.prod⁻¹ • d)) j k := by
  rw [intervalVisits_shift]
  unfold intervalVisits
  apply Finset.sum_congr rfl
  intro i hi
  have hit := (Finset.mem_Ico.mp hi).2
  have hil : i ≤ middle.length := by omega
  simp only [pathVisitFlag, cutTrajectory_append_segment pre middle suf i hil d]
  rfl

/-- Translate an off-diagonal term in (5.7) exactly to its own ordered
middle segment, after transporting the initial label through the pre. -/
theorem visitMixedDifference_segment (B : Finset L) (pre middle suf : List G)
    (d : L) (f : ℕ → ℂ) :
    visitMixedDifference (pathVisitFlag B (pre ++ (middle ++ suf)) d) f
      pre.length (pre.length + middle.length) =
      visitMixedDifference (pathVisitFlag B middle (pre.prod⁻¹ • d)) f 0 middle.length := by
  have h₁ := pathVisitFlag_segment_visits B pre middle suf d 0
    (middle.length + 1) le_rfl
  have h₂ := pathVisitFlag_segment_visits B pre middle suf d 1
    (middle.length + 1) le_rfl
  have h₃ := pathVisitFlag_segment_visits B pre middle suf d 0
    middle.length (Nat.le_succ _)
  have h₄ := pathVisitFlag_segment_visits B pre middle suf d 1
    middle.length (Nat.le_succ _)
  simp only [Nat.add_zero, ← Nat.add_assoc] at h₁ h₂ h₃ h₄
  simp only [visitMixedDifference, intervalMixedDifference, h₁, h₂, h₃, h₄]

/-- On a segment with both cut labels present, the actual two-ended term of
(5.7) equals the second count difference used by the Fourier mask. -/
theorem visitMixedDifference_segment_both (B : Finset L) (pre middle suf : List G)
    (d : L) (f : ℕ → ℂ) (hm : 0 < middle.length)
    (hstart : pre.prod⁻¹ • d ∈ B)
    (hfinish : cutTrajectory middle middle.length (pre.prod⁻¹ • d) ∈ B) :
    visitMixedDifference (pathVisitFlag B (pre ++ (middle ++ suf)) d) f
      pre.length (pre.length + middle.length) =
      secondVisitDifference f (wordVisitCount B middle (pre.prod⁻¹ • d)) := by
  rw [visitMixedDifference_segment]
  exact visitMixedDifference_eq_secondVisitDifference B middle _ hm hstart hfinish f

variable [Fintype I] [DecidableEq I]

omit [Group G] in
theorem mem_matrixKernelWords_append (as bs : List (Matrix I I (GroupAlgebra G))) (gs : List G) :
    gs ∈ matrixKernelWords (as ++ bs) ↔
      ∃ u ∈ matrixKernelWords as, ∃ v ∈ matrixKernelWords bs, u ++ v = gs := by
  induction as generalizing gs with
  | nil => simp [matrixKernelWords]
  | cons a as ih =>
    constructor
    · intro h
      rw [List.cons_append, matrixKernelWords] at h
      obtain ⟨⟨g, w⟩, hw, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hg, hw⟩ := Finset.mem_product.mp hw
      obtain ⟨u, hu, v, hv, he⟩ := (ih w).mp hw
      refine ⟨g :: u, ?_, v, hv, by simp [he]⟩
      exact Finset.mem_image.mpr ⟨(g, u), Finset.mem_product.mpr ⟨hg, hu⟩, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [matrixKernelWords] at hu
      obtain ⟨⟨g, w⟩, hw, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hg, hw⟩ := Finset.mem_product.mp hw
      rw [List.cons_append, matrixKernelWords]
      exact Finset.mem_image.mpr ⟨(g, w ++ v), Finset.mem_product.mpr ⟨hg, (ih _).mpr
        ⟨w, hw, v, hv, rfl⟩⟩, rfl⟩

omit [Group G] in
theorem matrixKernelWordCoeff_append (as bs : List (Matrix I I (GroupAlgebra G)))
    (u v : List G) (hu : u ∈ matrixKernelWords as) :
    matrixKernelWordCoeff (as ++ bs) (u ++ v) =
      matrixKernelWordCoeff as u * matrixKernelWordCoeff bs v := by
  induction as generalizing u with
  | nil =>
    obtain rfl : u = [] := Finset.mem_singleton.mp hu
    simp [matrixKernelWordCoeff]
  | cons a as ih =>
    rw [matrixKernelWords] at hu
    obtain ⟨⟨g, w⟩, hw, rfl⟩ := Finset.mem_image.mp hu
    simp only [List.cons_append, matrixKernelWordCoeff]
    rw [ih w (Finset.mem_product.mp hw).2, mul_assoc]

omit [Group G] in
/-- Split sums over tuples into independent left and right support choices,
with no loss of multiplicities or change of order. -/
theorem sum_matrixKernelWords_append {A : Type*} [AddCommMonoid A]
    (as bs : List (Matrix I I (GroupAlgebra G))) (f : List G → A) :
    (∑ gs ∈ matrixKernelWords (as ++ bs), f gs) =
      ∑ u ∈ matrixKernelWords as, ∑ v ∈ matrixKernelWords bs, f (u ++ v) := by
  let cat (p : List G × List G) := p.1 ++ p.2
  have hset : matrixKernelWords (as ++ bs) =
      ((matrixKernelWords as) ×ˢ (matrixKernelWords bs)).image cat := by
    ext w
    rw [mem_matrixKernelWords_append, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, h, rfl⟩
      exact ⟨u, (Finset.mem_product.mp h).1, v, (Finset.mem_product.mp h).2, rfl⟩
  have hinj : Set.InjOn cat (↑(matrixKernelWords as ×ˢ matrixKernelWords bs) : Set (List G × List G)) := by
    intro u hu v hv h
    have hlu := matrixKernelWords_length as u.1 (Finset.mem_product.mp hu).1
    have hlv := matrixKernelWords_length as v.1 (Finset.mem_product.mp hv).1
    exact Prod.ext (List.append_inj h (hlu.trans hlv.symm)).1 (List.append_inj h (hlu.trans hlv.symm)).2
  rw [hset, Finset.sum_image hinj, Finset.sum_product]

end BC4lean.SL3Z
