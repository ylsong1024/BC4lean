import BC4lean.SL3ZCutInsertion
import BC4lean.SL3ZMatrixMaskExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The explicit finite-label collapse at a cut -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {I G L : Type*} [Fintype I]

/-- The linear map obtained by summing the selected label slices. -/
noncomputable def matrixLabelSliceLinear (x : L) :
    PiLp 2 (fun _ : I => L2Group (G × L)) →ₗ[ℂ] PiLp 2 (fun _ : I => L2Group G) where
  toFun ξ := matrixLabelSlice ξ x
  map_add' a b := by
    apply PiLp.ext
    intro i
    exact map_add (labelSliceLinear x) (a i) (b i)
  map_smul' c ξ := by
    apply PiLp.ext
    intro i
    exact map_smul (labelSliceLinear x) c (ξ i)

/-- The norm bound for the sum of finite slices, by Cauchy–Schwarz on
the cut set and the squared norm decomposition by labels. -/
theorem norm_sum_matrixLabelSlice_le (B : Finset L)
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) :
    ‖∑ x ∈ B, matrixLabelSlice ξ x‖ ≤ Real.sqrt (B.card : ℝ) * ‖ξ‖ := by
  have h₀ (x : L) : ‖matrixLabelSlice ξ x‖ ^ 2 = ∑ i, ‖labelSlice (ξ i) x‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have hsum : Summable (fun x => ‖matrixLabelSlice ξ x‖ ^ 2) := by
    simp only [h₀]
    exact summable_sum (fun i _ => summable_norm_sq_labelSlice (ξ i))
  have hs : ∑ x ∈ B, ‖matrixLabelSlice ξ x‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [norm_sq_matrixLabelSlices]
    exact hsum.sum_le_tsum B (fun x _ => sq_nonneg _)
  have hcs : (∑ x ∈ B, ‖matrixLabelSlice ξ x‖) ^ 2 ≤
      (B.card : ℝ) * ∑ x ∈ B, ‖matrixLabelSlice ξ x‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun x => ‖matrixLabelSlice ξ x‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Remove the cut label by summing exactly those fibers in the finite set.
This definition exposes the coefficients, not only the adjoint norm. -/
noncomputable def matrixCutRemove (B : Finset L) :
    PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  (∑ x ∈ B, matrixLabelSliceLinear x).mkContinuous (Real.sqrt (B.card : ℝ)) (fun ξ => by
    simp only [LinearMap.sum_apply]
    exact norm_sum_matrixLabelSlice_le B ξ)

theorem norm_matrixCutRemove_le (B : Finset L) :
    ‖matrixCutRemove (G := G) (I := I) B‖ ≤ Real.sqrt (B.card : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The inserted vector is copied into precisely the selected label coordinates. -/
theorem matrixCutInsert_apply (B : Finset L) (ξ : PiLp 2 (fun _ : I => L2Group G))
    (i : I) (g : G) (D : L) :
    matrixCutInsert B ξ i (g, D) = if D ∈ B then ξ i g else 0 := by
  have h := congrArg (fun v : L2Group G => v g) (labelSlice_cutInsertVector B (ξ i) D)
  change cutInsertVector B (ξ i) (g, D) = _
  by_cases hD : D ∈ B <;> simpa [labelSlice_apply, hD] using h

/-- Removing a label sums its actual entries over the finite cut set. -/
theorem matrixCutRemove_apply (B : Finset L) (ξ : PiLp 2 (fun _ : I => L2Group (G × L)))
    (i : I) (g : G) : matrixCutRemove B ξ i g = ∑ D ∈ B, ξ i (g, D) := by
  change ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => L2Group G) i)
    ((∑ x ∈ B, matrixLabelSliceLinear x) ξ)) g = _
  simp only [LinearMap.sum_apply, map_sum, PiLp.proj_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- Collapse both outside labels by attaching the two finite cut vectors. -/
noncomputable def cutCompress (B C : Finset L)
    (T : PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L))) :
    PiLp 2 (fun _ : I => L2Group G) →L[ℂ] PiLp 2 (fun _ : I => L2Group G) :=
  (matrixCutRemove B).comp (T.comp (matrixCutInsert C))

theorem norm_cutCompress_le (B C : Finset L)
    (T : PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L))) :
    ‖cutCompress B C T‖ ≤ Real.sqrt (B.card : ℝ) * ‖T‖ * Real.sqrt (C.card : ℝ) := by
  unfold cutCompress
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (norm_matrixCutRemove_le _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_matrixCutInsert_le _) (norm_nonneg _))) (norm_nonneg _)
    (Real.sqrt_nonneg _)

/-- For the same finite cut set at both ends, the norm cost is its cardinality. -/
theorem norm_cutCompress_same_le (B : Finset L)
    (T : PiLp 2 (fun _ : I => L2Group (G × L)) →L[ℂ] PiLp 2 (fun _ : I => L2Group (G × L))) :
    ‖cutCompress B B T‖ ≤ (B.card : ℝ) * ‖T‖ := by
  refine (norm_cutCompress_le B B T).trans_eq ?_
  calc
    _ = (Real.sqrt (B.card : ℝ)) ^ 2 * ‖T‖ := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

variable [DecidableEq I] [Group G] [MulAction G L] {N : ℕ} [NeZero N]

/-- A two-ended collapsed segment selects the initial cut fibers and requires
that the final cut label is in the endpoint set. This equality uses the actual
ordered full matrix expansion, not a norm of independent monomials. -/
theorem cutCompress_matrixMaskKernelChain_apply (B C S : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G))) (ξ : PiLp 2 (fun _ : I => L2Group G))
    (i : I) (x : G) :
    cutCompress B C (matrixMaskKernelChain S f as) ξ i x =
      ∑ D ∈ B, ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * f (wordVisitCount S gs D : ZMod N) *
          (if gs.prod⁻¹ • D ∈ C then ξ j (gs.prod⁻¹ * x) else 0) := by
  unfold cutCompress
  simp only [ContinuousLinearMap.comp_apply, matrixCutRemove_apply, matrixMaskKernelChain_apply,
    matrixCutInsert_apply]

/-- The full matrix count mask on one segment, with both endpoint labels removed. -/
theorem norm_cutCompress_matrixMaskKernelChain_le [Nonempty L]
    (B S : Finset L) (f : ZMod N → ℂ) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M)
    (as : List (Matrix I I (GroupAlgebra G))) :
    ‖cutCompress B B (matrixMaskKernelChain S f as)‖ ≤
      (B.card : ℝ) * ((N : ℝ) * M) * (as.map reducedMatrixNorm).prod := by
  refine (norm_cutCompress_same_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_matrixMaskKernelChain_le S f M hM as) (by positivity)

/-- Remove only the initial label: keep the final label variable of the incoming vector. -/
theorem matrixCutRemove_mask_apply (B S : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group (G × L))) (i : I) (x : G) :
    ((matrixCutRemove B).comp (matrixMaskKernelChain S f as)) ξ i x =
      ∑ D ∈ B, ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * f (wordVisitCount S gs D : ZMod N) *
          ξ j (gs.prod⁻¹ * x, gs.prod⁻¹ • D) := by
  simp only [ContinuousLinearMap.comp_apply, matrixCutRemove_apply, matrixMaskKernelChain_apply]

/-- Remove only the final label: the incoming vector is copied into the
selected final cut fibers, and the initial label remains a variable. -/
theorem matrixMask_cutInsert_apply (C S : Finset L) (f : ZMod N → ℂ)
    (as : List (Matrix I I (GroupAlgebra G)))
    (ξ : PiLp 2 (fun _ : I => L2Group G)) (i : I) (x : G) (D : L) :
    ((matrixMaskKernelChain S f as).comp (matrixCutInsert C)) ξ i (x, D) =
      ∑ gs ∈ matrixKernelWords as, ∑ j,
        matrixKernelWordCoeff as gs i j * f (wordVisitCount S gs D : ZMod N) *
          (if gs.prod⁻¹ • D ∈ C then ξ j (gs.prod⁻¹ * x) else 0) := by
  simp only [ContinuousLinearMap.comp_apply, matrixMaskKernelChain_apply, matrixCutInsert_apply]

theorem norm_matrixCutRemove_mask_le [Nonempty L] (B S : Finset L)
    (f : ZMod N → ℂ) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M) (as : List (Matrix I I (GroupAlgebra G))) :
    ‖(matrixCutRemove B).comp (matrixMaskKernelChain S f as)‖ ≤
      Real.sqrt (B.card : ℝ) * ((N : ℝ) * M) * (as.map reducedMatrixNorm).prod := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (norm_matrixCutRemove_le _) (norm_matrixMaskKernelChain_le S f M hM as)
    (norm_nonneg _) (Real.sqrt_nonneg _)

theorem norm_matrixMask_cutInsert_le [Nonempty L] (C S : Finset L)
    (f : ZMod N → ℂ) (M : ℝ) (hM : ∀ k, ‖f k‖ ≤ M) (as : List (Matrix I I (GroupAlgebra G))) :
    ‖(matrixMaskKernelChain S f as).comp (matrixCutInsert C)‖ ≤
      ((N : ℝ) * M) * (as.map reducedMatrixNorm).prod * Real.sqrt (C.card : ℝ) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  exact mul_le_mul (norm_matrixMaskKernelChain_le S f M hM as) (norm_matrixCutInsert_le _)
    (norm_nonneg _) (mul_nonneg (by positivity)
      (List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))))

end BC4lean.SL3Z
