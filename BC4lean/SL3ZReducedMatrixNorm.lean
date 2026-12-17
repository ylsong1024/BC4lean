import BC4lean.SL3ZEndpointEntryNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Finite regular-operator matrices -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Isometric inclusion of a single coordinate in a finite Hilbert sum. -/
noncomputable def coordIn (i : I) : H →L[ℂ] PiLp 2 (fun _ : I => H) := by
  let L : H →ₗ[ℂ] PiLp 2 (fun _ : I => H) :=
    (WithLp.linearEquiv 2 ℂ (I → H)).symm.toLinearMap.comp
      (LinearMap.single (R := ℂ) (φ := fun _ : I => H) i)
  exact L.mkContinuous 1 fun x => by
    change ‖(PiLp.single 2 i x : PiLp 2 (fun _ : I => H))‖ ≤ 1 * ‖x‖
    rw [PiLp.norm_single, one_mul]

@[simp] theorem coordIn_apply (i : I) (x : H) :
    coordIn i x = (PiLp.single 2 i x : PiLp 2 (fun _ : I => H)) := rfl

/-- Represent an operator matrix on the finite square sum by its entries. -/
noncomputable def matrixAction (A : Matrix I I (H →L[ℂ] H)) :
    PiLp 2 (fun _ : I => H) →L[ℂ] PiLp 2 (fun _ : I => H) :=
  ∑ i, ∑ j, (coordIn i).comp ((A i j).comp (PiLp.proj 2 (fun _ : I => H) j))

theorem matrixAction_apply (A : Matrix I I (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : I => H)) (i : I) :
    matrixAction A x i = ∑ j, A i j (x j) := by
  classical
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => H) i) (matrixAction A x) = _
  unfold matrixAction
  simp only [sum_apply, map_sum, ContinuousLinearMap.comp_apply, coordIn_apply,
    PiLp.proj_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Testing on a one-coordinate vector bounds each entry by the full norm. -/
theorem norm_regular_matrix_entry_le (A : Matrix I I (H →L[ℂ] H)) (i j : I) :
    ‖A i j‖ ≤ ‖matrixAction A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h : matrixAction A (PiLp.single 2 j x) i = A i j x := by
    rw [matrixAction_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  calc
    ‖A i j x‖ = ‖matrixAction A (PiLp.single 2 j x) i‖ := congrArg norm h.symm
    _ ≤ ‖matrixAction A (PiLp.single 2 j x)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖matrixAction A‖ * ‖(PiLp.single 2 j x : PiLp 2 (fun _ : I => H))‖ :=
      (matrixAction A).le_opNorm _
    _ = _ := by rw [PiLp.norm_single]

/-- The sum of the entry norms is an upper bound for the full norm. -/
theorem norm_regular_matrix_le_sum (A : Matrix I I (H →L[ℂ] H)) :
    ‖matrixAction A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold matrixAction
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun j _ => ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simp only [ContinuousLinearMap.comp_apply, coordIn_apply, PiLp.proj_apply, PiLp.norm_single]
  exact ((A i j).le_opNorm (x j)).trans (mul_le_mul_of_nonneg_left
    (PiLp.norm_apply_le x j) (norm_nonneg _))

section Regular

variable {G : Type*} [Group G]

/-- The operator norm of the canonical amplified regular action. -/
noncomputable def reducedMatrixNorm (a : Matrix I I (GroupAlgebra G)) : ℝ :=
  ‖matrixAction (Matrix.of (fun i j => integratedRepresentation (a i j)))‖

theorem reducedNorm_entry_le_reducedMatrixNorm (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    reducedNorm (a i j) ≤ reducedMatrixNorm a :=
  norm_regular_matrix_entry_le (H := L2Group G) (Matrix.of (fun i j => integratedRepresentation (a i j))) i j

theorem reducedMatrixNorm_le_sum (a : Matrix I I (GroupAlgebra G)) :
    reducedMatrixNorm a ≤ ∑ i, ∑ j, reducedNorm (a i j) :=
  norm_regular_matrix_le_sum (H := L2Group G) (Matrix.of (fun i j => integratedRepresentation (a i j)))

/-- The two reduced matrix norms in the endpoint identification are equivalent.
This uses the actual amplified regular actions on both groups. -/
theorem reducedMatrixNorm_endpoint_comparison {X : Type*} [MulAction G X]
    {label : I → X} {o : X} (u : ∀ i, Endpoint.Transporter (G := G) (label i) o)
    (a : Endpoint.Block (G := G) (R := ℂ) label) :
    reducedMatrixNorm (Endpoint.blockCoords u a) ≤
      (Fintype.card I : ℝ) ^ 2 * reducedMatrixNorm (Endpoint.ambientBlock a) ∧
    reducedMatrixNorm (Endpoint.ambientBlock a) ≤
      (Fintype.card I : ℝ) ^ 2 * reducedMatrixNorm (Endpoint.blockCoords u a) := by
  have h (i j : I) : reducedNorm (Endpoint.ambientBlock a i j) =
      reducedNorm (Endpoint.blockCoords u a i j) :=
    Endpoint.reducedNorm_endpointEntry (u i) (u j) (a i j)
  constructor
  · refine (reducedMatrixNorm_le_sum _).trans ?_
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, reducedMatrixNorm (Endpoint.ambientBlock a) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (h i j).symm.trans_le (reducedNorm_entry_le_reducedMatrixNorm _ i j)
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]
  · refine (reducedMatrixNorm_le_sum _).trans ?_
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, reducedMatrixNorm (Endpoint.blockCoords u a) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (h i j).trans_le (reducedNorm_entry_le_reducedMatrixNorm _ i j)
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

end Regular

end BC4lean.SL3Z
