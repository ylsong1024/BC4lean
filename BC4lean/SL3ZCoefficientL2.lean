import BC4lean.SL3ZMatrixWeight
import BC4lean.SL3ZReducedMatrixNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The coefficient square-sum bound from equation (2.4) -/

namespace BC4lean.SL3Z

open scoped Matrix.Norms.L2Operator BigOperators ENNReal

variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G]

omit [DecidableEq I] in
private theorem row_bound (M : Matrix I I ℂ) (x : EuclideanSpace ℂ I) (i : I) :
    ‖(M.mulVec (WithLp.ofLp x)) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
  have h := norm_sum_le Finset.univ (fun j => M i j * x j)
  simp only [norm_mul] at h
  have h' : ‖(M.mulVec (WithLp.ofLp x)) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := h
  calc
    _ ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h' 2
    _ ≤ (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [PiLp.norm_sq_eq_of_L2]

/-- Pointwise the Euclidean operator norm is bounded by the Hilbert–Schmidt norm. -/
theorem opNorm_sq_le_sum_entry_sq (M : Matrix I I ℂ) :
    ‖M‖ ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  let s : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2
  have hs : 0 ≤ s := by exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖M i j‖
  let L := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) M
  have hb (x : EuclideanSpace ℂ I) : ‖L x‖ ≤ Real.sqrt s * ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 ≤ s * ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ) (L x)]
      change (∑ i, ‖(L x).ofLp i‖ ^ 2) ≤ (∑ i, ∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => row_bound M x i
    have h : ‖L x‖ ^ 2 ≤ (Real.sqrt s * ‖x‖) ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hs] using hsq
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h
  have hL : ‖M‖ ≤ Real.sqrt s :=
    ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg s) hb
  exact (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans_eq (Real.sq_sqrt hs)

private theorem matrixAction_delta_column (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    matrixAction (Matrix.of (fun k l => integratedRepresentation (a k l)))
      (PiLp.single 2 j (L2Group.delta (1 : G))) i = GroupAlgebra.toL2 (a i j) := by
  rw [matrixAction_apply, Finset.sum_eq_single j]
  · simp [GroupAlgebra.toL2]
  · intro b _ hb
    simp [hb]
  · simp

/-- Each column square-sum is bounded by the squared norm of the amplified
regular operator, by testing it on one unit delta vector. -/
theorem sum_column_coeff_sq_le (a : Matrix I I (GroupAlgebra G)) (j : I) :
    (∑ i, ∑' g, ‖(a i j).coeff g‖ ^ 2) ≤ (reducedMatrixNorm a) ^ 2 := by
  let T := matrixAction (Matrix.of (fun k l => integratedRepresentation (a k l)))
  let x : PiLp 2 (fun _ : I => L2Group G) := PiLp.single 2 j (L2Group.delta (1 : G))
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hle : ‖T x‖ ≤ reducedMatrixNorm a := by
    change ‖T x‖ ≤ ‖T‖
    simpa only [hx, mul_one] using T.le_opNorm x
  calc
    _ = ‖T x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro i _
      rw [show T x i = GroupAlgebra.toL2 (a i j) from matrixAction_delta_column a i j,
        L2Group.norm_sq]
      apply tsum_congr
      intro g
      rw [GroupAlgebra.toL2, integratedRepresentation_delta_one]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hle 2

omit [Fintype I] [DecidableEq I] in
private theorem summable_coeff_sq (a : Matrix I I (GroupAlgebra G)) (i j : I) :
    Summable (fun g => ‖(a i j).coeff g‖ ^ 2) := by
  simpa only [GroupAlgebra.toL2, integratedRepresentation_delta_one] using
    L2Group.summable_norm_sq (GroupAlgebra.toL2 (a i j))

/-- The squared form of the coefficient estimate (2.4), with the manuscript's
pointwise operator-norm weights and amplified regular norm. -/
theorem matrixWeight_sum_sq_le (a : Matrix I I (GroupAlgebra G)) :
    (∑' g, (matrixWeight a g) ^ 2) ≤ (Fintype.card I : ℝ) * reducedMatrixNorm a ^ 2 := by
  let c (i j : I) (g : G) := ‖(a i j).coeff g‖ ^ 2
  have hc (i j : I) : Summable (c i j) := summable_coeff_sq a i j
  have hsum (i : I) : Summable (fun g => ∑ j, c i j g) :=
    summable_sum fun j _ => hc i j
  have hsum' : Summable (fun g => ∑ i, ∑ j, c i j g) :=
    summable_sum fun i _ => hsum i
  have hpoint (g : G) : (matrixWeight a g) ^ 2 ≤ ∑ i, ∑ j, c i j g := by
    rw [matrixWeight_apply]
    exact opNorm_sq_le_sum_entry_sq (Matrix.of fun i j => (a i j).coeff g)
  have hs : Summable (fun g => (matrixWeight a g) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpoint hsum'
  calc
    _ ≤ ∑' g, ∑ i, ∑ j, c i j g := Summable.tsum_le_tsum hpoint hs hsum'
    _ = ∑ i, ∑ j, ∑' g, c i j g := by
      rw [Summable.tsum_finsetSum (fun i _ => hsum i)]
      exact Finset.sum_congr rfl (fun i _ => Summable.tsum_finsetSum (fun j _ => hc i j))
    _ = ∑ j, ∑ i, ∑' g, c i j g := Finset.sum_comm
    _ ≤ ∑ _j : I, reducedMatrixNorm a ^ 2 :=
      Finset.sum_le_sum fun j _ => sum_column_coeff_sq_le a j
    _ = _ := by simp

/-- Equation (2.4) in its square-root form. -/
theorem matrixWeight_l2_le (a : Matrix I I (GroupAlgebra G)) :
    Real.sqrt (∑' g, (matrixWeight a g) ^ 2) ≤
      Real.sqrt (Fintype.card I : ℝ) * reducedMatrixNorm a := by
  calc
    _ ≤ Real.sqrt ((Fintype.card I : ℝ) * reducedMatrixNorm a ^ 2) :=
      Real.sqrt_le_sqrt (matrixWeight_sum_sq_le a)
    _ = _ := by
      have ha : 0 ≤ reducedMatrixNorm a := norm_nonneg _
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

end BC4lean.SL3Z
