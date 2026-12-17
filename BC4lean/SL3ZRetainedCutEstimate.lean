import BC4lean.SL3ZWordVisitPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The visit-mask norm bound with both labels retained, in the scalar old index -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L : Type*} [Group G] [MulAction G L]

/-- Enumerate tuples of support elements, without merging those with equal full product. -/
noncomputable def kernelWords : List (GroupAlgebra G) → Finset (List G)
  | [] => {[]}
  | a :: as => (a.coeff.support ×ˢ kernelWords as).image (fun p => p.1 :: p.2)

/-- Multiply the coefficients along the originally ordered tuple. -/
def kernelWordCoeff : List (GroupAlgebra G) → List G → ℂ
  | [], [] => 1
  | a :: as, g :: gs => a.coeff g * kernelWordCoeff as gs
  | _, _ => 0

/-- Retain a label at every cut and insert the same character phase there. -/
noncomputable def phaseKernelChain (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) :
    List (GroupAlgebra G) → L2Group (G × L) →L[ℂ] L2Group (G × L)
  | [] => wordPhaseCLM B z hz []
  | a :: as => (wordPhaseCLM B z hz []).comp
      ((integrateLabelShift diagonalLabelShift a).comp (phaseKernelChain B z hz as))

omit [Group G] in
private theorem injective_consPair : Function.Injective (fun p : G × List G => p.1 :: p.2) := by
  intro p q h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

/-- Exact finite coefficient expansion. It retains the order and phase of every
tuple, while the operator product still uses the original reduced norms. -/
theorem phaseKernelChain_expansion (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (as : List (GroupAlgebra G)) :
    phaseKernelChain B z hz as =
      ∑ gs ∈ kernelWords as, kernelWordCoeff as gs • wordPhaseCLM B z hz gs := by
  induction as with
  | nil => simp [phaseKernelChain, kernelWords, kernelWordCoeff]
  | cons a as ih =>
    rw [phaseKernelChain, ih, kernelWords, Finset.sum_image injective_consPair.injOn,
      Finset.sum_product]
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [ContinuousLinearMap.comp_apply, integrateLabelShift, sum_apply, smul_apply,
      map_sum, map_smul, kernelWordCoeff, wordPhaseCLM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro gs _
    rw [mul_comm]

/-- The chain of phase operators is controlled by the product of the untwisted
reduced norms, without taking absolute values of the old coefficients. -/
theorem norm_phaseKernelChain_le [Nonempty L] (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (as : List (GroupAlgebra G)) :
    ‖phaseKernelChain B z hz as‖ ≤ (as.map reducedNorm).prod := by
  induction as with
  | nil => exact norm_wordPhaseCLM_le B z hz []
  | cons a as ih =>
    rw [phaseKernelChain, List.map_cons, List.prod_cons]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hP := norm_wordPhaseCLM_le (G := G) B z hz []
    have hA := ContinuousLinearMap.opNorm_comp_le
      (integrateLabelShift (X := L) diagonalLabelShift a) (phaseKernelChain B z hz as)
    calc
      _ ≤ 1 * (‖integrateLabelShift (X := L) diagonalLabelShift a‖ *
          ‖phaseKernelChain B z hz as‖) :=
        mul_le_mul hP hA (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_mul, norm_integrateLabelShift_diagonal_eq]
        exact mul_le_mul_of_nonneg_left ih (reducedNorm_nonneg a)

variable {N : ℕ} [NeZero N]

private theorem retainedStdChar_norm (k : ZMod N) : ‖ZMod.stdAddChar k‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle k)

/-- The Fourier-assembled chain keeps both labels. Its coefficient mask will
later be compressed at one or both endpoints. -/
noncomputable def maskKernelChain (B : Finset L) (f : ZMod N → ℂ)
    (as : List (GroupAlgebra G)) : L2Group (G × L) →L[ℂ] L2Group (G × L) :=
  ∑ k : ZMod N, visitFourierCoeff f k • phaseKernelChain B (ZMod.stdAddChar k)
    (retainedStdChar_norm k) as

theorem maskKernelChain_expansion (B : Finset L) (f : ZMod N → ℂ)
    (as : List (GroupAlgebra G)) :
    maskKernelChain B f as =
      ∑ gs ∈ kernelWords as, kernelWordCoeff as gs • wordVisitMaskCLM B f gs := by
  simp only [maskKernelChain, phaseKernelChain_expansion, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro gs _
  simp only [wordVisitMaskCLM, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl (fun k _ => by rw [mul_comm])

/-- The retained-label scalar mask bound, without a factor from the total
number of possible labels. This does not collapse an endpoint or cover (5.6). -/
theorem norm_maskKernelChain_le [Nonempty L] (B : Finset L) (f : ZMod N → ℂ) (M : ℝ)
    (hM : ∀ v, ‖f v‖ ≤ M) (as : List (GroupAlgebra G)) :
    ‖maskKernelChain B f as‖ ≤ ((N : ℝ) * M) * (as.map reducedNorm).prod := by
  apply norm_visitFourier_phaseSum_le f M _ hM
  · exact List.prod_nonneg (List.forall_mem_map.mpr (fun a _ => reducedNorm_nonneg a))
  · intro k
    exact norm_phaseKernelChain_le B _ _ as

end BC4lean.SL3Z
