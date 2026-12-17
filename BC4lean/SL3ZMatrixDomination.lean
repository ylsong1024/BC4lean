import BC4lean.SL3ZMatrixRingNorm
import BC4lean.SL3ZReducedMatrixNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # Matrix regular norm domination without a size-dependent loss -/

namespace BC4lean.SL3Z

open scoped Matrix.Norms.L2Operator BigOperators ENNReal Classical

variable {G I : Type*} [Fintype I]

/-- Regard a finite family of group Hilbert vectors as a Euclidean vector
at each group element. -/
noncomputable def matrixFiber (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) :
    EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm fun i => ξ i x

omit [Fintype I] in
@[simp] theorem matrixFiber_apply (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) (i : I) :
    matrixFiber ξ x i = ξ i x := rfl

private theorem matrixFiber_norm_sq (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) :
    ‖matrixFiber ξ x‖ ^ 2 = ∑ i, ‖ξ i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

private theorem summable_matrixFiber_norm_sq (ξ : PiLp 2 (fun _ : I => L2Group G)) :
    Summable (fun x => ‖matrixFiber ξ x‖ ^ 2) := by
  simp only [matrixFiber_norm_sq]
  exact summable_sum fun i _ => L2Group.summable_norm_sq (ξ i)

/-- The pointwise Euclidean norms of a vector in the amplified regular
representation, viewed as a nonnegative scalar Hilbert-space vector. -/
noncomputable def matrixVectorProfile (ξ : PiLp 2 (fun _ : I => L2Group G)) : L2Group G :=
  ⟨fun x => (‖matrixFiber ξ x‖ : ℂ), (L2Group.mem_iff _).mpr <| by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      summable_matrixFiber_norm_sq ξ⟩

@[simp] theorem matrixVectorProfile_apply (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) :
    matrixVectorProfile ξ x = (‖matrixFiber ξ x‖ : ℂ) := rfl

@[simp] theorem norm_matrixVectorProfile (ξ : PiLp 2 (fun _ : I => L2Group G)) :
    ‖matrixVectorProfile ξ‖ = ‖ξ‖ := by
  have h : ‖matrixVectorProfile ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [L2Group.norm_sq, PiLp.norm_sq_eq_of_L2]
    simp only [matrixVectorProfile_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      matrixFiber_norm_sq, L2Group.norm_sq]
    exact Summable.tsum_finsetSum fun i _ => L2Group.summable_norm_sq (ξ i)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

variable [DecidableEq I] [Group G]

/-- The amplified regular action expressed fiberwise, using the common support
of the operator-norm coefficient kernel. -/
theorem matrixFiber_matrixAction (a : Matrix I I (GroupAlgebra G))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) :
    matrixFiber (matrixAction (Matrix.of fun i j => integratedRepresentation (a i j)) ξ) x =
      ∑ g ∈ (matrixWeight a).support, (EuclideanSpace.equiv I ℂ).symm
        ((coefficientMatrix a g).mulVec (WithLp.ofLp (matrixFiber ξ (g⁻¹ * x)))) := by
  apply PiLp.ext
  intro i
  rw [matrixFiber_apply, matrixAction_apply]
  change _ = (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => ℂ) i)
    (∑ g ∈ (matrixWeight a).support, (EuclideanSpace.equiv I ℂ).symm
      ((coefficientMatrix a g).mulVec (WithLp.ofLp (matrixFiber ξ (g⁻¹ * x)))))
  rw [map_sum]
  simp only [lp.coeFn_sum, Finset.sum_apply, Matrix.of_apply, integratedRepresentation_apply]
  change (∑ j, ∑ g ∈ (a i j).coeff.support, (a i j).coeff g * ξ j (g⁻¹ * x)) =
    ∑ g ∈ (matrixWeight a).support, ∑ j, (a i j).coeff g * ξ j (g⁻¹ * x)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_subset (support_entry_subset_matrixWeight a i j)
  intro g _ hg
  rw [Finsupp.notMem_support_iff.mp hg, zero_mul]

theorem norm_matrixFiber_apply_le (a : Matrix I I (GroupAlgebra G))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (x : G) :
    ‖matrixFiber (matrixAction (Matrix.of fun i j => integratedRepresentation (a i j)) ξ) x‖ ≤
      ‖integratedRepresentation (realKernel (matrixWeight a)) (matrixVectorProfile ξ) x‖ := by
  rw [matrixFiber_matrixAction, integratedRepresentation_apply, support_realKernel]
  simp only [coeff_realKernel, matrixVectorProfile_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real]
  have h : 0 ≤ ∑ g ∈ (matrixWeight a).support, matrixWeight a g * ‖matrixFiber ξ (g⁻¹ * x)‖ :=
    Finset.sum_nonneg fun g _ => mul_nonneg (norm_nonneg (coefficientMatrix a g)) (norm_nonneg _)
  rw [Real.norm_of_nonneg h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  exact (coefficientMatrix a g).l2_opNorm_mulVec (matrixFiber ξ (g⁻¹ * x))

/-- The unconditional norm dominates the amplified reduced operator norm with
constant one, as asserted in (2.3). -/
theorem reducedMatrixNorm_le_matrixUnconditionalNorm (a : Matrix I I (GroupAlgebra G)) :
    reducedMatrixNorm a ≤ matrixUnconditionalNorm a := by
  unfold reducedMatrixNorm matrixUnconditionalNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  let T := matrixAction (Matrix.of fun i j => integratedRepresentation (a i j))
  let U := integratedRepresentation (realKernel (matrixWeight a))
  change ‖T ξ‖ ≤ ‖U‖ * ‖ξ‖
  calc
    _ = ‖matrixVectorProfile (T ξ)‖ := (norm_matrixVectorProfile _).symm
    _ ≤ ‖U (matrixVectorProfile ξ)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [L2Group.norm_sq, L2Group.norm_sq]
      apply Summable.tsum_le_tsum _ (L2Group.summable_norm_sq _) (L2Group.summable_norm_sq _)
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      simpa only [matrixVectorProfile_apply, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        using norm_matrixFiber_apply_le a ξ x
    _ ≤ _ := by simpa only [norm_matrixVectorProfile] using U.le_opNorm (matrixVectorProfile ξ)

end BC4lean.SL3Z
