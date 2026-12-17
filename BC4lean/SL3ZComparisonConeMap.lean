import BC4lean.SL3ZComparisonCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-! # Functoriality of the path comparison cone -/

namespace BC4lean.SL3Z

open scoped unitInterval

variable {A B A' B' : Type*}
  [NormedRing A] [Algebra ℂ A] [NormedRing A'] [Algebra ℂ A']
  [NormedRing B] [NormedAlgebra ℂ B] [NormedRing B'] [NormedAlgebra ℂ B']

/-- Apply a commuting square on the first coordinate and pointwise on paths. -/
def comparisonConeMap (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A →ₐ[ℂ] A') (q : B →ₐ[ℂ] B') (hq : Continuous q)
    (h : ∀ a, q (φ a) = ψ (p a)) : comparisonCone φ →ₙₐ[ℂ] comparisonCone ψ where
  toFun x := ⟨(p x.val.1, (⟨q, hq⟩ : C(B, B')).comp x.val.2), by
    obtain ⟨h₀, h₁⟩ := (mem_comparisonCone φ x.val).mp x.property
    rw [mem_comparisonCone]
    constructor
    · exact (congrArg q h₀).trans (h x.val.1)
    · exact (congrArg q h₁).trans (map_zero q)⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_zero p
    · ext t
      exact map_zero q
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add p _ _
    · ext t
      exact map_add q (x.val.2 t) (y.val.2 t)
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul p _ _
    · ext t
      exact map_mul q (x.val.2 t) (y.val.2 t)
  map_smul' c x := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_smul p c _
    · ext t
      exact map_smul q c (x.val.2 t)

theorem continuous_comparisonConeMap (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A →ₐ[ℂ] A') (q : B →ₐ[ℂ] B') (hp : Continuous p) (hq : Continuous q)
    (h : ∀ a, q (φ a) = ψ (p a)) : Continuous (comparisonConeMap φ ψ p q hq h) := by
  apply Continuous.subtype_mk
  exact (hp.comp continuous_fst).prodMk
    ((ContinuousMap.continuous_postcomp (⟨q, hq⟩ : C(B, B'))).comp continuous_snd)
      |>.comp continuous_subtype_val

/-- Norm-preserving comparison squares give norm-preserving maps of cones. -/
theorem norm_comparisonConeMap_val (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A →ₐ[ℂ] A') (q : B →ₐ[ℂ] B') (hq : Continuous q)
    (h : ∀ a, q (φ a) = ψ (p a))
    (hpN : ∀ a, ‖p a‖ = ‖a‖) (hqN : ∀ b, ‖q b‖ = ‖b‖)
    (x : comparisonCone φ) :
    ‖(comparisonConeMap φ ψ p q hq h x).val‖ = ‖x.val‖ := by
  let Q : C(B, B') := ⟨q, hq⟩
  change ‖(p x.val.1, Q.comp x.val.2)‖ = ‖x.val‖
  rw [Prod.norm_def, Prod.norm_def, hpN]
  congr 1
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => by
      change ‖q (x.val.2 t)‖ ≤ ‖x.val.2‖
      rw [hqN]
      exact ContinuousMap.norm_coe_le_norm _ t
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => by
      rw [← hqN (x.val.2 t)]
      exact ContinuousMap.norm_coe_le_norm (Q.comp x.val.2) t

private theorem comparisonConeMap_symm_square (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A ≃ₐ[ℂ] A') (q : B ≃ₐ[ℂ] B')
    (h : ∀ a, q (φ a) = ψ (p a)) (a : A') : q.symm (ψ a) = φ (p.symm a) := by
  apply q.injective
  rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply]

/-- A commuting square of algebra equivalences with continuous inverse on the
path coordinate lifts to a ring equivalence of the nonunital mapping cones. -/
noncomputable def comparisonConeCongr (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A ≃ₐ[ℂ] A') (q : B ≃ₐ[ℂ] B') (hq : Continuous q) (hqi : Continuous q.symm)
    (h : ∀ a, q (φ a) = ψ (p a)) : comparisonCone φ ≃+* comparisonCone ψ where
  toFun := comparisonConeMap φ ψ p.toAlgHom q.toAlgHom hq h
  map_mul' := map_mul (comparisonConeMap φ ψ p.toAlgHom q.toAlgHom hq h)
  map_add' := map_add (comparisonConeMap φ ψ p.toAlgHom q.toAlgHom hq h)
  invFun := comparisonConeMap ψ φ p.symm.toAlgHom q.symm.toAlgHom hqi
    (comparisonConeMap_symm_square φ ψ p q h)
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact p.symm_apply_apply _
    · ext t
      exact q.symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact p.apply_symm_apply _
    · ext t
      exact q.apply_symm_apply _

theorem comparisonConeCongr_smul (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A ≃ₐ[ℂ] A') (q : B ≃ₐ[ℂ] B') (hq : Continuous q) (hqi : Continuous q.symm)
    (h : ∀ a, q (φ a) = ψ (p a)) (c : ℂ) (x : comparisonCone φ) :
    comparisonConeCongr φ ψ p q hq hqi h (c • x) =
      c • comparisonConeCongr φ ψ p q hq hqi h x :=
  map_smul (comparisonConeMap φ ψ p.toAlgHom q.toAlgHom hq h) c x

/-- The cone equivalence is a homeomorphism if the first coordinate is also
a homeomorphism. -/
noncomputable def comparisonConeHomeomorph (φ : A →ₐ[ℂ] B) (ψ : A' →ₐ[ℂ] B')
    (p : A ≃ₐ[ℂ] A') (q : B ≃ₐ[ℂ] B') (hp : Continuous p) (hpi : Continuous p.symm)
    (hq : Continuous q) (hqi : Continuous q.symm) (h : ∀ a, q (φ a) = ψ (p a)) :
    comparisonCone φ ≃ₜ comparisonCone ψ where
  toEquiv := (comparisonConeCongr φ ψ p q hq hqi h).toEquiv
  continuous_toFun := continuous_comparisonConeMap φ ψ p.toAlgHom q.toAlgHom hp hq h
  continuous_invFun := continuous_comparisonConeMap ψ φ p.symm.toAlgHom q.symm.toAlgHom hpi hqi
    (comparisonConeMap_symm_square φ ψ p q h)

end BC4lean.SL3Z
