import BC4lean.SL3ZComparisonCone
import BC4lean.SL3ZPolynomialIdempotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The exact index idempotent and its reduced path -/

namespace BC4lean.SL3Z

open scoped unitInterval

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]

private def indexPathEval (t : I) : C(I, B) →+* B where
  toFun f := f t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [NormedAlgebra ℂ B] in
/-- Evaluation at a parameter value commutes with the polynomial idempotent. -/
theorem eval_indexIdempotent (a b : C(I, B)) (t : I) :
    (indexPathEval t).mapMatrix (indexIdempotent a b) =
      indexIdempotent (a t) (b t) :=
  map_indexIdempotent (indexPathEval t) a b

/-- The polynomial difference of the full path and source belongs entrywise
to the actual path cone. The path is not discarded. -/
def indexConeDifference (φ : A →ₐ[ℂ] B) (a b : A) (aPath bPath : C(I, B))
    (ha₀ : aPath 0 = φ a) (hb₀ : bPath 0 = φ b)
    (h₁ : aPath 1 * bPath 1 = 1) (h₁' : bPath 1 * aPath 1 = 1) :
    Matrix (Fin 2) (Fin 2) (comparisonCone φ) :=
  Matrix.of fun i j =>
    ⟨(indexIdempotent a b i j - indexReference i j,
      indexIdempotent aPath bPath i j - indexReference i j), by
      rw [mem_comparisonCone]
      constructor
      · have hφ := map_indexIdempotent φ.toRingHom a b
        have hev := eval_indexIdempotent aPath bPath 0
        rw [ha₀, hb₀] at hev
        have hi := congrArg (fun m : Matrix (Fin 2) (Fin 2) B => m i j) (hev.trans hφ.symm)
        change (indexIdempotent aPath bPath i j) 0 = φ (indexIdempotent a b i j) at hi
        have hr : ((indexReference : Matrix (Fin 2) (Fin 2) C(I, B)) i j) 0 =
            φ ((indexReference : Matrix (Fin 2) (Fin 2) A) i j) := by
          fin_cases i <;> fin_cases j <;> simp [indexReference]
        simp only [ContinuousMap.sub_apply, map_sub]
        rw [hi, hr]
      · have hev := map_indexIdempotent_sub_reference (indexPathEval (1 : I))
          aPath bPath h₁ h₁'
        exact congrArg (fun m : Matrix (Fin 2) (Fin 2) B => m i j) hev⟩

/-- The reduced inverse path starts at the image of the finite lift and
ends at the actual reduced inverse. -/
noncomputable def affineInversePath (b inv : B) : C(I, B) where
  toFun t := (1 - (t.val : ℂ)) • b + (t.val : ℂ) • inv
  continuous_toFun :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).smul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)

@[simp] theorem affineInversePath_zero (b inv : B) : affineInversePath b inv 0 = b := by
  simp [affineInversePath]

@[simp] theorem affineInversePath_one (b inv : B) : affineInversePath b inv 1 = inv := by
  simp [affineInversePath]

/-- The affine choice in Lemma 3.1 gives a concrete matrix over the cone.
The existence and nonvanishing of a missing K-class are separate questions. -/
noncomputable def affineIndexConeDifference (φ : A →ₐ[ℂ] B) (a b : A) (inv : B)
    (hab : φ a * inv = 1) (hba : inv * φ a = 1) :
    Matrix (Fin 2) (Fin 2) (comparisonCone φ) :=
  indexConeDifference φ a b (ContinuousMap.const I (φ a)) (affineInversePath (φ b) inv)
    rfl (affineInversePath_zero _ _) (by simpa only [ContinuousMap.const_apply,
      affineInversePath_one] using hab) (by simpa only [ContinuousMap.const_apply,
      affineInversePath_one] using hba)

/-- The shifted idempotency identity for a reference projection. This is
the algebraic relation needed for the difference in the unitization. -/
theorem indexDifference_relation {R : Type*} [Ring R] (a b : R) :
    let d := indexIdempotent a b - indexReference
    d * d + indexReference * d + d * indexReference = d := by
  dsimp only
  noncomm_ring [indexIdempotent_mul_self, indexReference_mul_self]

end BC4lean.SL3Z
