import BC4lean.SL3ZTrajectoryAuxiliary
import BC4lean.GroupAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The actual group coefficient and endpoint transport in (5.5) -/

namespace BC4lean.SL3Z

open scoped BigOperators unitInterval Classical

variable {G L J M T : Type*} [Group G] [MulAction G L]
variable [Fintype J] [DecidableEq J]

/-- The label at a cut is the inverse image under the product of preceding gaps. -/
def cutTrajectory (gaps : List G) (i : ℕ) : L ≃ L where
  toFun D := (gaps.take i).prod⁻¹ • D
  invFun D := (gaps.take i).prod • D
  left_inv D := by simp
  right_inv D := by simp

@[simp] theorem cutTrajectory_zero (gaps : List G) (D : L) :
    cutTrajectory gaps 0 D = D := by simp [cutTrajectory]

theorem cutTrajectory_succ (gaps : List G) (i : ℕ) (hi : i < gaps.length) (D : L) :
    cutTrajectory gaps (i + 1) D = gaps[i]⁻¹ • cutTrajectory gaps i D := by
  change ((gaps.take (i + 1)).prod)⁻¹ • D =
    gaps[i]⁻¹ • ((gaps.take i).prod⁻¹ • D)
  rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton,
    mul_inv_rev, mul_smul]

theorem cutTrajectory_endpoint (gaps : List G) (D : L) :
    gaps.prod • cutTrajectory gaps gaps.length D = D := by
  simp [cutTrajectory]

/-- The finite actual set used by the auxiliary coefficient matrix for one prescribed grid. -/
noncomputable def gridFrequent (gaps : List G) (B : Finset L) : Finset L :=
  frequentTrajectories (fun i : Fin (gaps.length + 1) => cutTrajectory gaps i.val) B

theorem gridFrequent_card_le (gaps : List G) (B : Finset L) :
    (gridFrequent gaps B).card ≤ 2 * B.card :=
  card_frequentTrajectories_le _ _

/-- The auxiliary coefficient for a specific ordered tuple of gap products. -/
noncomputable def gridAuxMatrix (gaps : List G) (B : Finset L)
    (left right : L → J) (o special : J) (t : I) : Matrix J J ℂ :=
  trajectoryAuxMatrix (gridFrequent gaps B) left right o special t

theorem gridAuxMatrix_endpoint_transport (gaps : List G) (B : Finset L)
    (left right : L → J) (o special : J) (label : J → L) (allowed : J → Prop)
    (hl : ∀ z ∈ gridFrequent gaps B, allowed (left z) ∧ label (left z) = z)
    (hr : ∀ z ∈ gridFrequent gaps B, allowed (right z) ∧
      label (right z) = cutTrajectory gaps gaps.length z)
    (i j : J) (hne : gridAuxMatrix gaps B left right o special 1 i j ≠ 0) :
    allowed i ∧ allowed j ∧ gaps.prod • label j = label i := by
  apply trajectoryAuxMatrix_endpoint_supported _ left right o special
    (fun i j => allowed i ∧ allowed j ∧ gaps.prod • label j = label i) _ i j hne
  intro z hz
  refine ⟨(hl z hz).1, (hr z hz).1, ?_⟩
  rw [(hr z hz).2, (hl z hz).2, cutTrajectory_endpoint]

/-- A single finite tuple expansion of (5.5): the tuple weights and full
group products are kept fixed and only the new matrix coefficient varies. -/
noncomputable def deformTupleKernel (s : Finset T) (gaps : T → List G)
    (old : T → Matrix M M ℂ) (B : Finset L) (left right : T → L → J)
    (o special : J) (t : I) : Matrix (M × J) (M × J) (GroupAlgebra G) :=
  Matrix.of fun i j =>
    ∑ u ∈ s, MonoidAlgebra.single (gaps u).prod
      (old u i.1 j.1 * gridAuxMatrix (gaps u) B (left u) (right u) o special t i.2 j.2)

theorem deformTupleKernel_coeff (s : Finset T) (gaps : T → List G)
    (old : T → Matrix M M ℂ) (B : Finset L) (left right : T → L → J)
    (o special : J) (t : I) (i j : M × J) (g : G) :
    ((deformTupleKernel s gaps old B left right o special t) i j).coeff g =
      ∑ u ∈ s, if (gaps u).prod = g then
        old u i.1 j.1 * gridAuxMatrix (gaps u) B (left u) (right u) o special t i.2 j.2
        else 0 := by
  simp only [deformTupleKernel, Matrix.of_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Continuity of the actual deformed coefficients for a common finite support. -/
theorem continuous_deformTupleKernel_coeff (s : Finset T) (gaps : T → List G)
    (old : T → Matrix M M ℂ) (B : Finset L) (left right : T → L → J)
    (o special : J) (i j : M × J) (g : G) :
    Continuous (fun t =>
      ((deformTupleKernel s gaps old B left right o special t) i j).coeff g) := by
  simp only [deformTupleKernel_coeff]
  apply continuous_finsetSum
  intro u _
  by_cases h : (gaps u).prod = g
  · simp only [if_pos h]
    exact continuous_const.mul
      ((continuous_trajectoryAuxMatrix _ _ _ _ _).matrix_elem i.2 j.2)
  · simp only [if_neg h]
    exact continuous_const

/-- The deformation never adds group elements beyond the given full tuple products. -/
theorem support_deformTupleKernel (s : Finset T) (gaps : T → List G)
    (old : T → Matrix M M ℂ) (B : Finset L) (left right : T → L → J)
    (o special : J) (t : I) (i j : M × J) :
    ((deformTupleKernel s gaps old B left right o special t) i j).coeff.support ⊆
      s.image (fun u => (gaps u).prod) := by
  intro g hg
  by_contra h
  apply (Finsupp.mem_support_iff.mp hg)
  rw [deformTupleKernel_coeff]
  apply Finset.sum_eq_zero
  intro u hu
  have hu' : (gaps u).prod ≠ g := fun he => h (Finset.mem_image.mpr ⟨u, hu, he⟩)
  rw [if_neg hu']

/-- Every nonzero endpoint coefficient has the required transporter support,
even if several distinct original tuples give the same group element. -/
theorem deformTupleKernel_endpoint_transport (s : Finset T) (gaps : T → List G)
    (old : T → Matrix M M ℂ) (B : Finset L) (left right : T → L → J)
    (o special : J) (label : J → L) (allowed : J → Prop)
    (hl : ∀ u ∈ s, ∀ z ∈ gridFrequent (gaps u) B,
      allowed (left u z) ∧ label (left u z) = z)
    (hr : ∀ u ∈ s, ∀ z ∈ gridFrequent (gaps u) B,
      allowed (right u z) ∧ label (right u z) = cutTrajectory (gaps u) (gaps u).length z)
    (i j : M × J) (g : G)
    (hne : ((deformTupleKernel s gaps old B left right o special 1) i j).coeff g ≠ 0) :
    allowed i.2 ∧ allowed j.2 ∧ g • label j.2 = label i.2 := by
  by_contra hp
  apply hne
  rw [deformTupleKernel_coeff]
  apply Finset.sum_eq_zero
  intro u hu
  by_cases he : (gaps u).prod = g
  · rw [if_pos he]
    have hz : gridAuxMatrix (gaps u) B (left u) (right u) o special 1 i.2 j.2 = 0 := by
      by_contra hmat
      apply hp
      simpa only [he] using gridAuxMatrix_endpoint_transport (gaps u) B (left u) (right u)
        o special label allowed (hl u hu) (hr u hu) _ _ hmat
    rw [hz, mul_zero]
  · rw [if_neg he]

end BC4lean.SL3Z
