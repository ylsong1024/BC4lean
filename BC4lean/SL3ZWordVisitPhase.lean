import BC4lean.SL3ZDeformationKernel
import BC4lean.SL3ZVisitFourier
import BC4lean.SL3ZVisitPhase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The phase accumulated along an ordered group word -/

namespace BC4lean.SL3Z

open scoped BigOperators ENNReal Classical

variable {G L : Type*} [Group G] [MulAction G L]

/-- Count visits, including both endpoints, following the inverse transports
determined by the given word. -/
noncomputable def wordVisitCount (B : Finset L) : List G → L → ℕ
  | [], D => if D ∈ B then 1 else 0
  | g :: gs, D => (if D ∈ B then 1 else 0) + wordVisitCount B gs (g⁻¹ • D)

theorem cutTrajectory_cons_succ (g : G) (gs : List G) (i : ℕ) (D : L) :
    cutTrajectory (g :: gs) (i + 1) D = cutTrajectory gs i (g⁻¹ • D) := by
  change (((g :: gs).take (i + 1)).prod)⁻¹ • D =
    ((gs.take i).prod)⁻¹ • (g⁻¹ • D)
  rw [List.take_succ_cons, List.prod_cons, mul_inv_rev, mul_smul]

/-- The recursive count is exactly the finite cut count used in the selection rule. -/
theorem wordVisitCount_eq_cutCount (B : Finset L) (gs : List G) (D : L) :
    wordVisitCount B gs D =
      trajectoryVisits (fun i : Fin (gs.length + 1) => cutTrajectory gs i.val) B D := by
  induction gs generalizing D with
  | nil => simp [trajectoryVisits, wordVisitCount]
  | cons g gs ih =>
    unfold trajectoryVisits
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [wordVisitCount, Fin.val_zero, cutTrajectory_zero, Fin.val_succ,
      cutTrajectory_cons_succ]
    rw [ih]
    rfl

/-- There are exactly one more cuts than gaps, so the count never wraps
when lifted to a cyclic group of size two more than the number of gaps. -/
theorem wordVisitCount_le (B : Finset L) (gs : List G) (D : L) :
    wordVisitCount B gs D ≤ gs.length + 1 := by
  induction gs generalizing D with
  | nil => unfold wordVisitCount; split <;> simp
  | cons g gs ih =>
    have h := ih (g⁻¹ • D)
    unfold wordVisitCount
    rw [List.length_cons]
    split <;> omega

theorem wordVisitCount_cyclic_lift (B : Finset L) (gs : List G) (D : L) :
    (wordVisitCount B gs D : ZMod (gs.length + 2)).val = wordVisitCount B gs D :=
  ZMod.val_natCast_of_lt ((wordVisitCount_le B gs D).trans_lt (Nat.lt_succ_self _))

/-- One cut contributes either the chosen unit complex number or one. -/
noncomputable def wordPhaseAt (B : Finset L) (z : ℂ) (D : L) : ℂ :=
  if D ∈ B then z else 1

theorem norm_wordPhaseAt (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) (D : L) :
    ‖wordPhaseAt B z D‖ = 1 := by
  unfold wordPhaseAt
  split <;> simp [hz]

/-- Insert the visit phase at each cut between the actual diagonal-label shifts. -/
noncomputable def wordPhaseAction (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) :
    List G → L2Group (G × L) → L2Group (G × L)
  | [], ξ => pointwisePhaseVector (fun p => wordPhaseAt B z p.2)
      (fun p => norm_wordPhaseAt B z hz p.2) ξ
  | g :: gs, ξ => pointwisePhaseVector (fun p => wordPhaseAt B z p.2)
      (fun p => norm_wordPhaseAt B z hz p.2)
      (reindexL2Vector (diagonalLabelShift g) (wordPhaseAction B z hz gs ξ))

@[simp] theorem norm_wordPhaseAction (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (gs : List G) (ξ : L2Group (G × L)) : ‖wordPhaseAction B z hz gs ξ‖ = ‖ξ‖ := by
  induction gs with
  | nil => exact norm_pointwisePhaseVector _ _ _
  | cons g gs ih =>
    rw [wordPhaseAction, norm_pointwisePhaseVector, norm_reindexL2Vector, ih]

/-- The cut phases act by the exact character of the number of visits;
the group and label coordinates are transported by the original full product. -/
theorem wordPhaseAction_apply (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (gs : List G) (ξ : L2Group (G × L)) (x : G) (D : L) :
    wordPhaseAction B z hz gs ξ (x, D) =
      z ^ wordVisitCount B gs D * ξ (gs.prod⁻¹ * x, gs.prod⁻¹ • D) := by
  induction gs generalizing x D with
  | nil =>
    simp only [wordPhaseAction, pointwisePhaseVector_apply, wordVisitCount, List.prod_nil,
      inv_one, one_mul, one_smul, wordPhaseAt]
    split <;> simp
  | cons g gs ih =>
    rw [wordPhaseAction, pointwisePhaseVector_apply, reindexL2Vector_apply]
    change wordPhaseAt B z D * wordPhaseAction B z hz gs ξ (g⁻¹ * x, g⁻¹ • D) = _
    rw [ih, wordVisitCount, pow_add, List.prod_cons, mul_inv_rev, mul_assoc, mul_smul]
    unfold wordPhaseAt
    split <;> simp [mul_assoc]

private noncomputable def wordPhaseCut (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) :
    L2Group (G × L) →L[ℂ] L2Group (G × L) :=
  (pointwisePhase (fun p => wordPhaseAt B z p.2)
    (fun p => norm_wordPhaseAt B z hz p.2)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The ordered product of the actual unitary cut phases and diagonal shifts. -/
noncomputable def wordPhaseCLM (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) :
    List G → L2Group (G × L) →L[ℂ] L2Group (G × L)
  | [] => wordPhaseCut B z hz
  | g :: gs => (wordPhaseCut B z hz).comp
      ((reindexL2 (diagonalLabelShift g)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (wordPhaseCLM B z hz gs))

theorem wordPhaseCLM_eq_action (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1)
    (gs : List G) (ξ : L2Group (G × L)) :
    wordPhaseCLM B z hz gs ξ = wordPhaseAction B z hz gs ξ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [wordPhaseCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih]
    rfl

theorem norm_wordPhaseCLM_le (B : Finset L) (z : ℂ) (hz : ‖z‖ = 1) (gs : List G) :
    ‖wordPhaseCLM B z hz gs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ξ
  rw [wordPhaseCLM_eq_action, norm_wordPhaseAction, one_mul]

variable {N : ℕ} [NeZero N]

private theorem norm_wordStdChar (k : ZMod N) : ‖ZMod.stdAddChar k‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle k)

private theorem wordStdChar_pow (k : ZMod N) (m : ℕ) :
    ZMod.stdAddChar k ^ m = ZMod.stdAddChar (k * (m : ZMod N)) := by
  rw [← ZMod.stdAddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

/-- The finite count mask for a single prescribed word, as an operator
linear combination of the cut-phase products. -/
noncomputable def wordVisitMaskCLM (B : Finset L) (f : ZMod N → ℂ) (gs : List G) :
    L2Group (G × L) →L[ℂ] L2Group (G × L) :=
  ∑ k : ZMod N, visitFourierCoeff f k • wordPhaseCLM B (ZMod.stdAddChar k) (norm_wordStdChar k) gs

theorem wordVisitMaskCLM_apply (B : Finset L) (f : ZMod N → ℂ) (gs : List G)
    (ξ : L2Group (G × L)) (x : G) (D : L) :
    wordVisitMaskCLM B f gs ξ (x, D) =
      f (wordVisitCount B gs D : ZMod N) * ξ (gs.prod⁻¹ * x, gs.prod⁻¹ • D) := by
  simp only [wordVisitMaskCLM, sum_apply, smul_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, wordPhaseCLM_eq_action, wordPhaseAction_apply,
    wordStdChar_pow]
  conv_rhs => rw [visitFourier_expansion f (wordVisitCount B gs D : ZMod N), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem norm_wordVisitMaskCLM_le (B : Finset L) (f : ZMod N → ℂ) (M : ℝ)
    (hM : ∀ v, ‖f v‖ ≤ M) (gs : List G) : ‖wordVisitMaskCLM B f gs‖ ≤ (N : ℝ) * M := by
  unfold wordVisitMaskCLM
  simpa only [mul_one] using norm_visitFourier_phaseSum_le f M 1 hM zero_le_one
    (fun k => wordPhaseCLM B (ZMod.stdAddChar k) (norm_wordStdChar k) gs)
    (fun k => norm_wordPhaseCLM_le B (ZMod.stdAddChar k) (norm_wordStdChar k) gs)

end BC4lean.SL3Z
