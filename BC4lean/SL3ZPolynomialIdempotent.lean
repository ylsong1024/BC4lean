import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The exact polynomial representatives of Section 3 -/

namespace BC4lean.SL3Z

open Matrix

variable {R S : Type*} [Ring R] [Ring S]

/-- The lower scalar reference idempotent of (3.1). -/
def indexReference : Matrix (Fin 2) (Fin 2) R := !![0, 0; 0, 1]

@[simp] theorem indexReference_mul_self :
    (indexReference : Matrix (Fin 2) (Fin 2) R) * indexReference = indexReference := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [indexReference, Matrix.mul_apply, Fin.sum_univ_two]

/-- The manuscript's polynomial invertible matrix (V(a,b)). -/
def indexMatrix (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -(1 - a * b); 1 - b * a, (1 + (1 - b * a)) * b]

/-- Its polynomial inverse, without any invertibility requirement on (a,b). -/
def indexMatrixInv (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![(1 + (1 - b * a)) * b, 1 - b * a; -(1 - a * b), a]

@[simp] theorem indexMatrix_mul_inv (a b : R) :
    indexMatrix a b * indexMatrixInv a b = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [indexMatrix, indexMatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

@[simp] theorem indexMatrixInv_mul (a b : R) :
    indexMatrixInv a b * indexMatrix a b = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [indexMatrix, indexMatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

/-- Equation (3.1), written in terms of the two inverse defects. -/
def indexIdempotent (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![(1 - b * a)^2, (1 - b * a) * (1 + (1 - b * a)) * b;
     a * (1 - b * a), 1 - (1 - a * b)^2]

theorem indexIdempotent_eq_conj (a b : R) :
    indexIdempotent a b = indexMatrixInv a b * indexReference * indexMatrix a b := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [indexIdempotent, indexMatrix, indexMatrixInv, indexReference,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> noncomm_ring

/-- No smallness assumption on the inverse defects is needed. -/
@[simp] theorem indexIdempotent_mul_self (a b : R) :
    indexIdempotent a b * indexIdempotent a b = indexIdempotent a b := by
  rw [indexIdempotent_eq_conj]
  simp only [mul_assoc, ← mul_assoc (indexMatrix a b), indexMatrix_mul_inv,
    one_mul, ← mul_assoc indexReference, indexReference_mul_self]

theorem indexIdempotent_of_inverse (a b : R) (hab : a * b = 1) (hba : b * a = 1) :
    indexIdempotent a b = indexReference := by
  simp [indexIdempotent, indexReference, hab, hba]

/-- Functoriality in the unital coefficient algebra. -/
theorem map_indexIdempotent (f : R →+* S) (a b : R) :
    f.mapMatrix (indexIdempotent a b) = indexIdempotent (f a) (f b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [indexIdempotent, RingHom.mapMatrix_apply]

/-- If the images of the lifting pair are inverses, the whole matrix defect
maps to zero. This does not identify the K-theory boundary class. -/
theorem map_indexIdempotent_sub_reference (f : R →+* S) (a b : R)
    (hab : f a * f b = 1) (hba : f b * f a = 1) :
    f.mapMatrix (indexIdempotent a b - indexReference) = 0 := by
  rw [map_sub, map_indexIdempotent, indexIdempotent_of_inverse _ _ hab hba]
  have h : f.mapMatrix (indexReference : Matrix (Fin 2) (Fin 2) R) = indexReference := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [indexReference, RingHom.mapMatrix_apply]
  rw [h, sub_self]

/-- The intertwinement identity (3.2) in any unital ring. -/
theorem idempotent_defect_intertwiner (p e : R) (he : e * e = e) :
    p * (1 + (p - e) * (2 * e - 1)) - (1 + (p - e) * (2 * e - 1)) * e =
      (p * p - p) * (2 * e - 1) := by
  noncomm_ring [he]

end BC4lean.SL3Z
