import BC4lean.SL3ZMatrixWeight
import BC4lean.SL3ZReducedMatrixNorm
import BC4lean.SL3ZUnconditionalStar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Entrywise models of the two finite matrix completions -/

namespace BC4lean.SL3Z

open UniformSpace

variable {G I : Type*} [Group G]

/-- Place every finite scalar kernel in the unconditional completion. -/
noncomputable def unconditionalMatrixEntries (a : Matrix I I (GroupAlgebra G)) :
    I → I → UnconditionalCompletion G :=
  fun i j => (toUnconditionalFinite (a i j) : UnconditionalCompletion G)

/-- Place every finite scalar kernel in the concrete reduced group C-star algebra. -/
noncomputable def reducedMatrixEntries (a : Matrix I I (GroupAlgebra G)) :
    I → I → ReducedGroupCStar G := fun i j => integratedToReduced (a i j)

private theorem piPi_norm_le [Fintype I] {B : Type*} [SeminormedAddCommGroup B]
    (a : I → I → B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖a i j‖ ≤ c) :
    ‖a‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr (h i)

private theorem norm_entry_le_piPi [Fintype I] {B : Type*} [SeminormedAddCommGroup B]
    (a : I → I → B) (i j : I) : ‖a i j‖ ≤ ‖a‖ :=
  (norm_le_pi_norm (a i) j).trans (norm_le_pi_norm a i)

private theorem sum_le_card_sq [Fintype I] {B : Type*} [SeminormedAddCommGroup B]
    (a : I → I → B) : ∑ i, ∑ j, ‖a i j‖ ≤ (Fintype.card I : ℝ) ^ 2 * ‖a‖ := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, ‖a‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_entry_le_piPi a i j
    _ = _ := by simp [pow_two, mul_assoc]

theorem norm_unconditionalMatrixEntries_entry (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    ‖unconditionalMatrixEntries a i j‖ = Endpoint.unconditionalScalarNorm (a i j) := by
  rw [unconditionalMatrixEntries, Completion.norm_coe, norm_toUnconditionalFinite]

theorem norm_unconditionalMatrixEntries_comparison [Fintype I] [DecidableEq I] (a : Matrix I I (GroupAlgebra G)) :
    ‖unconditionalMatrixEntries a‖ ≤ matrixUnconditionalNorm a ∧
    matrixUnconditionalNorm a ≤ (Fintype.card I : ℝ) ^ 2 * ‖unconditionalMatrixEntries a‖ := by
  constructor
  · apply piPi_norm_le _ (norm_nonneg _)
    intro i j
    rw [norm_unconditionalMatrixEntries_entry]
    exact scalarUnconditionalNorm_le_matrix a i j
  · refine (matrixUnconditionalNorm_le_sum a).trans ?_
    simp only [← norm_unconditionalMatrixEntries_entry (a := a)]
    exact sum_le_card_sq (unconditionalMatrixEntries a)

theorem norm_reducedMatrixEntries_comparison [Fintype I] [DecidableEq I] (a : Matrix I I (GroupAlgebra G)) :
    ‖reducedMatrixEntries a‖ ≤ reducedMatrixNorm a ∧
    reducedMatrixNorm a ≤ (Fintype.card I : ℝ) ^ 2 * ‖reducedMatrixEntries a‖ := by
  constructor
  · apply piPi_norm_le _ (norm_nonneg _)
    intro i j
    exact (norm_integratedToReduced (a i j)).le.trans (reducedNorm_entry_le_reducedMatrixNorm a i j)
  · refine (reducedMatrixNorm_le_sum a).trans ?_
    calc
      _ = ∑ i, ∑ j, ‖reducedMatrixEntries a i j‖ := by
        simp only [reducedMatrixEntries, norm_integratedToReduced]
      _ ≤ _ := sum_le_card_sq (reducedMatrixEntries a)

theorem denseRange_unconditionalMatrixEntries :
    DenseRange (unconditionalMatrixEntries (G := G) (I := I)) := by
  have h : DenseRange (fun a : GroupAlgebra G =>
      (toUnconditionalFinite a : UnconditionalCompletion G)) :=
    Completion.denseRange_coe (α := UnconditionalFinite G)
  exact DenseRange.piMap fun _ => DenseRange.piMap fun _ => h

theorem denseRange_reducedMatrixEntries :
    DenseRange (reducedMatrixEntries (G := G) (I := I)) :=
  DenseRange.piMap fun _ => DenseRange.piMap fun _ => denseRange_integratedToReduced

theorem matrixEntries_comparison (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    unconditionalComparison (unconditionalMatrixEntries a i j) = reducedMatrixEntries a i j :=
  unconditionalComparison_coe (toUnconditionalFinite (a i j))

private theorem cauchySeq_iff_matrix_size {B : Type*} [SeminormedAddCommGroup B]
    (b : ℕ → B) (d : ℕ × ℕ → ℝ) (C : ℝ) (hd : ∀ k, 0 ≤ d k)
    (h₁ : ∀ k, dist (b k.1) (b k.2) ≤ d k)
    (h₂ : ∀ k, d k ≤ C * dist (b k.1) (b k.2)) :
    CauchySeq b ↔ Filter.Tendsto d Filter.atTop (nhds 0) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  constructor
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Filter.Tendsto (fun k => C * dist (b k.1) (b k.2)) Filter.atTop (nhds 0) from
        by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h) hd h₂
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg) h₁

/-- A sequence is Cauchy for the actual unconditional matrix distances exactly
when its entrywise image is Cauchy in the finite product of Banach completions. -/
theorem cauchySeq_unconditionalMatrixEntries [Fintype I] [DecidableEq I]
    (a : ℕ → Matrix I I (GroupAlgebra G)) :
    CauchySeq (fun n => unconditionalMatrixEntries (a n)) ↔
      Filter.Tendsto (fun k : ℕ × ℕ => matrixUnconditionalNorm (a k.1 - a k.2))
        Filter.atTop (nhds 0) := by
  have h (k : ℕ × ℕ) : unconditionalMatrixEntries (a k.1 - a k.2) =
      unconditionalMatrixEntries (a k.1) - unconditionalMatrixEntries (a k.2) := by
    funext i j
    exact Completion.coe_sub (toUnconditionalFinite (a k.1 i j))
      (toUnconditionalFinite (a k.2 i j))
  apply cauchySeq_iff_matrix_size _ (fun k => matrixUnconditionalNorm (a k.1 - a k.2))
    ((Fintype.card I : ℝ) ^ 2) (fun _ => norm_nonneg _)
  · intro k
    simpa only [h, dist_eq_norm] using (norm_unconditionalMatrixEntries_comparison
      (a k.1 - a k.2)).1
  · intro k
    simpa only [h, dist_eq_norm] using (norm_unconditionalMatrixEntries_comparison
      (a k.1 - a k.2)).2

/-- The corresponding statement for the actual amplified regular-operator norm. -/
theorem cauchySeq_reducedMatrixEntries [Fintype I] [DecidableEq I]
    (a : ℕ → Matrix I I (GroupAlgebra G)) :
    CauchySeq (fun n => reducedMatrixEntries (a n)) ↔
      Filter.Tendsto (fun k : ℕ × ℕ => reducedMatrixNorm (a k.1 - a k.2))
        Filter.atTop (nhds 0) := by
  have h (k : ℕ × ℕ) : reducedMatrixEntries (a k.1 - a k.2) =
      reducedMatrixEntries (a k.1) - reducedMatrixEntries (a k.2) := by
    funext i j
    exact map_sub integratedToReduced (a k.1 i j) (a k.2 i j)
  apply cauchySeq_iff_matrix_size _ (fun k => reducedMatrixNorm (a k.1 - a k.2))
    ((Fintype.card I : ℝ) ^ 2) (fun _ => norm_nonneg _)
  · intro k
    simpa only [h, dist_eq_norm] using (norm_reducedMatrixEntries_comparison
      (a k.1 - a k.2)).1
  · intro k
    simpa only [h, dist_eq_norm] using (norm_reducedMatrixEntries_comparison
      (a k.1 - a k.2)).2

private theorem piPi_norm_eq {B C : Type*} [Fintype I]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C]
    (a : I → I → B) (b : I → I → C) (h : ∀ i j, ‖a i j‖ = ‖b i j‖) :
    ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · exact piPi_norm_le _ (norm_nonneg _) fun i j => (h i j).le.trans (norm_entry_le_piPi b i j)
  · exact piPi_norm_le _ (norm_nonneg _) fun i j => (h i j).ge.trans (norm_entry_le_piPi a i j)

/-- In the finite product norms the two realizations of the same support block
have *equal* norm, although we only use equivalence of the manuscript's norms. -/
theorem norm_unconditionalMatrixEntries_endpoint [Fintype I] {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a : Endpoint.Block (G := G) (R := ℂ) label) :
    ‖unconditionalMatrixEntries (Endpoint.ambientBlock a)‖ =
      ‖unconditionalMatrixEntries (Endpoint.blockCoords u a)‖ := by
  apply piPi_norm_eq
  intro i j
  simp only [norm_unconditionalMatrixEntries_entry]
  exact Endpoint.unconditionalScalarNorm_endpointEntry (u i) (u j) (a i j)

/-- The reduced product norms likewise agree on the dense endpoint block. -/
theorem norm_reducedMatrixEntries_endpoint [Fintype I] {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a : Endpoint.Block (G := G) (R := ℂ) label) :
    ‖reducedMatrixEntries (Endpoint.ambientBlock a)‖ =
      ‖reducedMatrixEntries (Endpoint.blockCoords u a)‖ := by
  apply piPi_norm_eq
  intro i j
  simp only [reducedMatrixEntries, norm_integratedToReduced]
  exact Endpoint.reducedNorm_endpointEntry (u i) (u j) (a i j)

private theorem unconditionalMatrixEntries_sub
    (a b : Matrix I I (GroupAlgebra G)) :
    unconditionalMatrixEntries (a - b) =
      unconditionalMatrixEntries a - unconditionalMatrixEntries b := by
  funext i j
  exact Completion.coe_sub (toUnconditionalFinite (a i j)) (toUnconditionalFinite (b i j))

private theorem reducedMatrixEntries_sub
    (a b : Matrix I I (GroupAlgebra G)) :
    reducedMatrixEntries (a - b) = reducedMatrixEntries a - reducedMatrixEntries b := by
  funext i j
  exact map_sub integratedToReduced (a i j) (b i j)

/-- Exact distances between pairs of finite unconditional endpoint matrices in the product model. -/
theorem dist_unconditionalMatrixEntries_endpoint [Fintype I] {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a b : Endpoint.Block (G := G) (R := ℂ) label) :
    dist (unconditionalMatrixEntries (Endpoint.ambientBlock a))
      (unconditionalMatrixEntries (Endpoint.ambientBlock b)) =
      dist (unconditionalMatrixEntries (Endpoint.blockCoords u a))
        (unconditionalMatrixEntries (Endpoint.blockCoords u b)) := by
  simpa only [dist_eq_norm, map_sub, unconditionalMatrixEntries_sub] using
    norm_unconditionalMatrixEntries_endpoint u (a - b)

/-- Exact distances between pairs of finite reduced endpoint matrices in the product model. -/
theorem dist_reducedMatrixEntries_endpoint [Fintype I] {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a b : Endpoint.Block (G := G) (R := ℂ) label) :
    dist (reducedMatrixEntries (Endpoint.ambientBlock a))
      (reducedMatrixEntries (Endpoint.ambientBlock b)) =
      dist (reducedMatrixEntries (Endpoint.blockCoords u a))
        (reducedMatrixEntries (Endpoint.blockCoords u b)) := by
  simpa only [dist_eq_norm, map_sub, reducedMatrixEntries_sub] using
    norm_reducedMatrixEntries_endpoint u (a - b)

end BC4lean.SL3Z
