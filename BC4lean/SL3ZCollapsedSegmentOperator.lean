import BC4lean.SL3ZOrdinaryMatrixChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The collapsed middle segment and its ordinary exterior pieces -/

namespace BC4lean.SL3Z
open scoped BigOperators ENNReal Classical

variable {G L I : Type*} [Group G] [MulAction G L] [Fintype I] [DecidableEq I]
variable {N : ℕ} [NeZero N]

/-- Sum the phase-mask weight over the two constrained cut ends of one word. -/
noncomputable def wordCollapseWeight (B C S : Finset L) (f : ZMod N → ℂ) (gs : List G) : ℂ :=
  ∑ D ∈ B, if gs.prod⁻¹ • D ∈ C then f (wordVisitCount S gs D : ZMod N) else 0

/-- The collapsed middle operator acts on the original Hilbert space with
one scalar weight for each ordered matrix coefficient. -/
theorem cutCompress_matrixMaskKernelChain_expansion (B C S : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) :
    cutCompress B C (matrixMaskKernelChain S f as) =
      ∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (wordCollapseWeight B C S f gs • regularOperator gs.prod) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  apply lp.ext
  funext x
  change cutCompress B C (matrixMaskKernelChain S f as) ξ i x =
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group G) i)
      ((∑ gs ∈ matrixKernelWords as, matrixTensorOperator (matrixKernelWordCoeff as gs)
        (wordCollapseWeight B C S f gs • regularOperator gs.prod)) ξ)) x
  simp only [cutCompress_matrixMaskKernelChain_apply, sum_apply, map_sum, PiLp.proj_apply,
    matrixTensorOperator_apply, smul_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, regularOperator_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro gs _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [wordCollapseWeight, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  split <;> simp [*, mul_assoc]

/-- Add the original outside products on both sides of the actual collapsed
middle segment. -/
noncomputable def collapsedSegmentOperator (B C S : Finset L) (f : ZMod N → ℂ)
    (pre middle suf : List (Matrix I I (GroupAlgebra G))) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  (ordinaryMatrixChain pre).comp
    ((cutCompress B C (matrixMaskKernelChain S f middle)).comp (ordinaryMatrixChain suf))

/-- The norm of a two-ended segment with its ordinary exterior pieces costs
only `|B| · N · M` times the original product of reduced norms. -/
theorem norm_collapsedSegmentOperator_le [Nonempty L]
    (B S : Finset L) (f : ZMod N → ℂ) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M)
    (pre middle suf : List (Matrix I I (GroupAlgebra G))) :
    ‖collapsedSegmentOperator B B S f pre middle suf‖ ≤
      (B.card : ℝ) * ((N : ℝ) * M) * ((pre ++ middle ++ suf).map reducedMatrixNorm).prod := by
  unfold collapsedSegmentOperator
  have hpre := norm_ordinaryMatrixChain_le pre
  have hsuf := norm_ordinaryMatrixChain_le suf
  have hmid := norm_cutCompress_matrixMaskKernelChain_le B S f M hM middle
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hp (as : List (Matrix I I (GroupAlgebra G))) : 0 ≤ (as.map reducedMatrixNorm).prod :=
    List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
  have hmid₀ : 0 ≤ (B.card : ℝ) * ((N : ℝ) * M) * (middle.map reducedMatrixNorm).prod :=
    (norm_nonneg _).trans hmid
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hcomp := ContinuousLinearMap.opNorm_comp_le
    (cutCompress B B (matrixMaskKernelChain S f middle)) (ordinaryMatrixChain suf)
  calc
    _ ≤ (pre.map reducedMatrixNorm).prod *
        (((B.card : ℝ) * ((N : ℝ) * M) * (middle.map reducedMatrixNorm).prod) *
          (suf.map reducedMatrixNorm).prod) :=
      mul_le_mul hpre (hcomp.trans (mul_le_mul hmid hsuf (norm_nonneg _) hmid₀))
        (norm_nonneg _) (hp pre)
    _ = _ := by simp only [List.map_append, List.prod_append]; ring

private theorem compose_regular_scaled_middle (u v w : G) (c : ℂ) :
    (regularOperator u).comp ((c • regularOperator v).comp (regularOperator w)) =
      c • regularOperator (u * (v * w)) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, regularOperator_apply, lp.coeFn_smul,
    Pi.smul_apply, mul_inv_rev, mul_assoc]

private theorem reverse_three_sums {A Y Z R : Type*} [AddCommMonoid R]
    (u : Finset A) (v : Finset Y) (w : Finset Z) (f : A → Y → Z → R) :
    (∑ c ∈ w, ∑ b ∈ v, ∑ a ∈ u, f a b c) = ∑ a ∈ u, ∑ b ∈ v, ∑ c ∈ w, f a b c := by
  calc
    _ = ∑ c ∈ w, ∑ a ∈ u, ∑ b ∈ v, f a b c :=
      Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ a ∈ u, ∑ c ∈ w, ∑ b ∈ v, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

/-- The unmodified pre- and post-cut factors concatenate with one collapsed
middle segment, keeping the order of all matrix and group products. -/
theorem collapsedSegmentOperator_expansion (B C S : Finset L) (f : ZMod N → ℂ)
    (pre middle suf : List (Matrix I I (GroupAlgebra G))) :
    collapsedSegmentOperator B C S f pre middle suf =
      ∑ u ∈ matrixKernelWords pre, ∑ v ∈ matrixKernelWords middle, ∑ w ∈ matrixKernelWords suf,
        matrixTensorOperator
          (matrixKernelWordCoeff pre u * (matrixKernelWordCoeff middle v * matrixKernelWordCoeff suf w))
          (wordCollapseWeight B C S f v • regularOperator (u.prod * (v.prod * w.prod))) := by
  rw [collapsedSegmentOperator, ordinaryMatrixChain_expansion pre,
    cutCompress_matrixMaskKernelChain_expansion, ordinaryMatrixChain_expansion suf]
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  rw [reverse_three_sums]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    matrixTensorOperator_comp, matrixTensorOperator_comp, mul_assoc,
    ContinuousLinearMap.comp_assoc, compose_regular_scaled_middle]

/-- The two-ended masked word weight is the sum of its actual global
mixed differences, indexed by the finitely many labels at the first cut. -/
theorem wordCollapseWeight_secondCutMask (B : Finset L) (pre middle suf : List G)
    (hm : 0 < middle.length) (f : ℕ → ℂ) :
    wordCollapseWeight B B B (secondCutMask middle.length f) middle =
      ∑ d ∈ B, visitMixedDifference
        (pathVisitFlag B (pre ++ (middle ++ suf)) (pre.prod • d)) f
        pre.length (pre.length + middle.length) := by
  unfold wordCollapseWeight
  apply Finset.sum_congr rfl
  intro d hd
  rw [visitMixedDifference_segment, inv_smul_smul]
  have he : cutTrajectory middle middle.length d = middle.prod⁻¹ • d := by simp [cutTrajectory]
  by_cases hlast : middle.prod⁻¹ • d ∈ B
  · rw [if_pos hlast, visitMixedDifference_eq_secondVisitDifference B middle d hm hd (he.symm ▸ hlast),
      secondCutMask, wordVisitCount_cyclic_lift]
  · rw [if_neg hlast]
    symm
    apply visitMixedDifference_right_absent _ _ _ _ hm
    simp only [pathVisitFlag, he, decide_eq_false_iff_not, hlast, not_false_eq_true]

end BC4lean.SL3Z
