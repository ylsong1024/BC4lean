import BC4lean.SL3ZGroupedDeformationEstimate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

/-! # Exact coefficient expansion for products within grid gaps -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical Matrix.Norms.L2Operator

variable {G M : Type*} [Group G] [Fintype M] [DecidableEq M]

/-- Group-algebra matrix with exactly one possible coefficient location. -/
noncomputable def matrixKernelSingle (g : G) (A : Matrix M M ℂ) : Matrix M M (GroupAlgebra G) :=
  Matrix.of fun i j => MonoidAlgebra.single g (A i j)

omit [DecidableEq M] in
theorem matrixKernelSingle_mul (g h : G) (A B : Matrix M M ℂ) :
    matrixKernelSingle g A * matrixKernelSingle h B = matrixKernelSingle (g * h) (A * B) := by
  ext i j : 1
  simp only [Matrix.mul_apply, matrixKernelSingle, Matrix.of_apply, MonoidAlgebra.single_mul_single]
  exact (map_sum (MonoidAlgebra.lsingle (R := ℂ) (S := ℂ) (g * h)) _ _).symm

omit [Group G] in
theorem matrix_eq_sum_kernelSingle (a : Matrix M M (GroupAlgebra G)) :
    a = ∑ g ∈ (matrixWeight a).support, matrixKernelSingle g (coefficientMatrix a g) := by
  ext i j : 1
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  simp only [Matrix.sum_apply, matrixKernelSingle, Matrix.of_apply, coefficientMatrix,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single]
  by_cases hh : h ∈ (matrixWeight a).support
  · rw [Finset.sum_eq_single h]
    · simp
    · intro g _ hg
      rw [Finsupp.single_eq_of_ne (Ne.symm hg)]
    · exact fun h' => (h' hh).elim
  · have hz : (a i j).coeff h = 0 :=
      Finsupp.notMem_support_iff.mp (fun h' => hh (support_entry_subset_matrixWeight a i j h'))
    rw [hz]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro g hg
    exact Finsupp.single_eq_of_ne (fun h' => hh (h' ▸ hg))

omit [Fintype M] in
private theorem matrixKernelSingle_one :
    matrixKernelSingle (1 : G) (1 : Matrix M M ℂ) = 1 := by
  ext i j
  by_cases h : i = j
  · simp [h, matrixKernelSingle, Matrix.one_apply, MonoidAlgebra.one_def]
  · simp [h, matrixKernelSingle, Matrix.one_apply]

/-- Exact coefficient expansion before combining group products within
a gap. Terms which cancel in the final support are still present. -/
theorem matrixKernel_gap_product_expansion (as : List (Matrix M M (GroupAlgebra G))) :
    as.prod = ∑ gs ∈ matrixKernelWords as,
      matrixKernelSingle gs.prod (matrixKernelWordCoeff as gs) := by
  induction as with
  | nil => simp [matrixKernelWords, matrixKernelWordCoeff, matrixKernelSingle_one]
  | cons a as ih =>
    conv_lhs => rw [List.prod_cons, matrix_eq_sum_kernelSingle a, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, matrixKernelSingle_mul]
    rw [matrixKernelWords, Finset.sum_image, Finset.sum_product]
    · rfl
    · intro u _ v _ he
      exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

theorem coefficientMatrix_gap_product (as : List (Matrix M M (GroupAlgebra G))) (g : G) :
    coefficientMatrix as.prod g =
      ∑ gs ∈ matrixKernelWords as, if gs.prod = g then matrixKernelWordCoeff as gs else 0 := by
  conv_lhs => rw [matrixKernel_gap_product_expansion as]
  ext i j
  simp only [coefficientMatrix, Matrix.of_apply, Matrix.sum_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, matrixKernelSingle, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro gs _
  by_cases h : gs.prod = g <;> simp [h]

/-- The regular representation sends a matrix product to composition on
the old Hilbert space, with the matrix indices still intact. -/
theorem regularMatrix_mul (a b : Matrix M M (GroupAlgebra G)) :
    matrixAction (Matrix.of (fun i j => integratedRepresentation ((a * b) i j))) =
      (matrixAction (Matrix.of (fun i j => integratedRepresentation (a i j)))).comp
        (matrixAction (Matrix.of (fun i j => integratedRepresentation (b i j)))) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply PiLp.ext
  intro i
  simp only [matrixAction_apply, ContinuousLinearMap.comp_apply, Matrix.of_apply,
    Matrix.mul_apply, map_sum, map_mul, sum_apply, mul_apply_eq_comp]
  exact Finset.sum_comm

/-- Products within an arbitrary grid gap preserve the required product
bound in the true reduced matrix norm. -/
theorem reducedMatrixNorm_gap_product_le (as : List (Matrix M M (GroupAlgebra G))) :
    reducedMatrixNorm as.prod ≤ (as.map reducedMatrixNorm).prod := by
  induction as with
  | nil =>
    change reducedMatrixNorm (1 : Matrix M M (GroupAlgebra G)) ≤ 1
    have h : matrixAction (Matrix.of (fun i j =>
        integratedRepresentation ((1 : Matrix M M (GroupAlgebra G)) i j))) =
        (1 : PiLp 2 (fun _ : M => L2Group G) →L[ℂ] PiLp 2 (fun _ : M => L2Group G)) := by
      apply ContinuousLinearMap.ext
      intro ξ
      apply PiLp.ext
      intro i
      rw [matrixAction_apply, Finset.sum_eq_single i]
      · simp [Matrix.one_apply]
      · intro j _ hj
        simp [Matrix.one_apply, Ne.symm hj]
      · simp
    rw [reducedMatrixNorm, h]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro ξ
    simp
  | cons a as ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    unfold reducedMatrixNorm at *
    rw [regularMatrix_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Cancelling gap products can be discarded even when the term applied
to a coefficient depends on the gap product. Only its dependence on
the coefficient itself must be linear. -/
theorem sum_gap_product_linear {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (as : List (Matrix M M (GroupAlgebra G))) (F : G → Matrix M M ℂ →ₗ[ℂ] A) :
    (∑ gs ∈ matrixKernelWords as, F gs.prod (matrixKernelWordCoeff as gs)) =
      ∑ g ∈ (matrixWeight as.prod).support, F g (coefficientMatrix as.prod g) := by
  let S := matrixKernelWords as
  let T := S.image List.prod
  have ht (gs : List G) (hgs : gs ∈ S) : gs.prod ∈ T := Finset.mem_image_of_mem _ hgs
  have hcoef (g : G) :
      coefficientMatrix as.prod g =
        ∑ gs ∈ S.filter (fun gs => gs.prod = g), matrixKernelWordCoeff as gs := by
    rw [coefficientMatrix_gap_product, Finset.sum_filter]
  have hs : (matrixWeight as.prod).support ⊆ T := by
    intro g hg
    by_contra hn
    have hc : coefficientMatrix as.prod g = 0 := by
      rw [hcoef]
      apply Finset.sum_eq_zero
      intro gs hgs
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hgs
      exact (hn (he ▸ ht gs hm)).elim
    exact Finsupp.mem_support_iff.mp hg (by rw [matrixWeight_apply]; change ‖coefficientMatrix as.prod g‖ = 0; rw [hc, norm_zero])
  calc
    _ = ∑ g ∈ T, ∑ gs ∈ S.filter (fun gs => gs.prod = g), F gs.prod (matrixKernelWordCoeff as gs) :=
      (Finset.sum_fiberwise_of_maps_to ht _).symm
    _ = ∑ g ∈ T, F g (coefficientMatrix as.prod g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hcoef, map_sum]
      apply Finset.sum_congr rfl
      intro gs hg
      rw [(Finset.mem_filter.mp hg).2]
    _ = _ := by
      symm
      apply Finset.sum_subset hs
      intro g _ hg
      have hc : coefficientMatrix as.prod g = 0 := by
        apply norm_eq_zero.mp
        change matrixWeight as.prod g = 0
        exact Finsupp.notMem_support_iff.mp hg
      rw [hc, map_zero]

/-- Evaluate the original coefficient tuples gap by gap, without
combining products within any gap. The old coefficients are multiplied
in their original order. -/
noncomputable def gridTupleSum {A : Type*} [AddCommMonoid A] [Module ℂ A] :
    List (List (Matrix M M (GroupAlgebra G))) → (List G → Matrix M M ℂ →ₗ[ℂ] A) → A
  | [], F => F [] 1
  | gap :: gaps, F => ∑ u ∈ matrixKernelWords gap,
      gridTupleSum gaps (fun gs =>
        (F (u.prod :: gs)).comp (LinearMap.mulLeft ℂ (matrixKernelWordCoeff gap u)))

/-- Regroup all tuples by gap product for any deformation linear in its
ordered old coefficient. This handles cancellation on every grouped
support, rather than assuming grouped supports are images. -/
theorem gridTupleSum_eq_grouped {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (gaps : List (List (Matrix M M (GroupAlgebra G)))) (F : List G → Matrix M M ℂ →ₗ[ℂ] A) :
    gridTupleSum gaps F =
      ∑ gs ∈ matrixKernelWords (gaps.map List.prod),
        F gs (matrixKernelWordCoeff (gaps.map List.prod) gs) := by
  induction gaps generalizing F with
  | nil => simp [gridTupleSum, matrixKernelWords, matrixKernelWordCoeff]
  | cons gap gaps ih =>
    simp only [gridTupleSum, ih, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [Finset.sum_comm]
    rw [List.map_cons, matrixKernelWords, Finset.sum_image, Finset.sum_product]
    · rw [Finset.sum_comm (s := (matrixWeight gap.prod).support)]
      apply Finset.sum_congr rfl
      intro gs _
      exact sum_gap_product_linear gap
        (fun g => (F (g :: gs)).comp
          (LinearMap.mulRight ℂ (matrixKernelWordCoeff (gaps.map List.prod) gs)))
    · intro u _ v _ he
      exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

/-- The reduced gap norm product is bounded by the reduced norms of all
original factors, even when the partition includes a zero-length gap. -/
theorem reducedMatrixNorm_grid_gap_products_le
    (gaps : List (List (Matrix M M (GroupAlgebra G)))) :
    ((gaps.map List.prod).map reducedMatrixNorm).prod ≤
      (gaps.flatten.map reducedMatrixNorm).prod := by
  induction gaps with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append, List.prod_append]
    have hP : 0 ≤ (a.map reducedMatrixNorm).prod :=
      List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
    have hs : 0 ≤ ((as.map List.prod).map reducedMatrixNorm).prod :=
      List.prod_nonneg (List.forall_mem_map.mpr (fun _ _ => norm_nonneg _))
    exact mul_le_mul (reducedMatrixNorm_gap_product_le a) ih hs hP

end BC4lean.SL3Z
