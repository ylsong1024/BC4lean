import BC4lean.SL3ZCloseIdempotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

/-! # The two exact polynomial identities in Lemma 4.1 -/

namespace BC4lean.SL3Z

open Matrix

variable {R : Type*} [Ring R]

/-- The upper corner embedding of an element, as in (4.3). -/
def upperCorner (a : R) : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, 0]

/-- The matrix (Z) of (4.4), with (D=1-HK) and (R=1-KH). -/
def longError (p e h : R) : Matrix (Fin 2) (Fin 2) R :=
  let k := closeIntertwiner p e
  !![0, -(p * (1 - k * h)); -((1 - h * k) * e), 0]

/-- The separate defect term (Z_0); it need not vanish before evaluation. -/
def longDefect (p e : R) : Matrix (Fin 2) (Fin 2) R :=
  upperCorner ((p * p - p) * (2 * e - 1))

/-- The polynomial (c' = W^{-1} Z). -/
def longDifference (p e h : R) : Matrix (Fin 2) (Fin 2) R :=
  indexMatrixInv (closeIntertwiner p e) h * longError p e h

/-- Equation (4.5): only the idempotency of the reference is assumed. -/
theorem long_first_identity (p e h : R) (he : e * e = e) :
    upperCorner p * indexMatrix (closeIntertwiner p e) h -
      indexMatrix (closeIntertwiner p e) h * upperCorner e =
        longError p e h + longDefect p e := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperCorner, indexMatrix, longError, longDefect]
  · exact idempotent_defect_intertwiner p e he
  · noncomm_ring

private theorem upperCorner_error (p e h : R) (he : e * e = e) :
    upperCorner p * longError p e h + longError p e h * upperCorner e - longError p e h =
      !![0, -((p * p - p) * (1 - closeIntertwiner p e * h)); 0, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperCorner, longError] <;> noncomm_ring [he]

/-- Equation (4.6): the entire new defect is expressed through the original defect.
The truncation and bounds on the lengths of its formal words are separate. -/
theorem long_second_identity (p e h : R) (he : e * e = e) :
    let W₁ := indexMatrixInv (closeIntertwiner p e) h
    let E := upperCorner e
    let c := longDifference p e h
    c * c + E * c + c * E - c =
      W₁ * (!![0, -((p * p - p) * (1 - closeIntertwiner p e * h)); 0, 0] -
        longDefect p e * c) := by
  dsimp only
  let W := indexMatrix (closeIntertwiner p e) h
  let W₁ := indexMatrixInv (closeIntertwiner p e) h
  let E := upperCorner e
  let P := upperCorner p
  let Z := longError p e h
  let Z₀ := longDefect p e
  let c := longDifference p e h
  have hW : W * W₁ = 1 := indexMatrix_mul_inv _ _
  have hW₁ : W₁ * W = 1 := indexMatrixInv_mul _ _
  have hWc : W * c = Z := by
    change W * (W₁ * Z) = Z
    rw [← mul_assoc, hW, one_mul]
  have hF : P * W - W * E = Z + Z₀ := long_first_identity p e h he
  have hWE : Z + W * E = P * W - Z₀ := by
    have h := congrArg (fun x => x + W * E - Z₀) hF
    abel_nf at h ⊢
    exact h.symm
  have hcalc : W * (c * c + E * c + c * E - c) = P * Z + Z * E - Z - Z₀ * c := by
    calc
      _ = (W * c + W * E) * c + (W * c) * E - W * c := by noncomm_ring
      _ = (P * W - Z₀) * c + Z * E - Z := by rw [hWc, hWE]
      _ = P * (W * c) + Z * E - Z - Z₀ * c := by noncomm_ring
      _ = _ := by rw [hWc]
  change c * c + E * c + c * E - c =
    W₁ * (!![0, -((p * p - p) * (1 - closeIntertwiner p e * h)); 0, 0] - Z₀ * c)
  calc
    _ = W₁ * (W * (c * c + E * c + c * E - c)) := by rw [← mul_assoc, hW₁, one_mul]
    _ = _ := by rw [hcalc, upperCorner_error p e h he]

/-- The algebraic conjugation in (4.7) after evaluating at an idempotent (p). -/
theorem long_conjugation (p e h : R) (hp : p * p = p) (he : e * e = e) :
    upperCorner e + longDifference p e h =
      indexMatrixInv (closeIntertwiner p e) h * upperCorner p *
        indexMatrix (closeIntertwiner p e) h := by
  let W := indexMatrix (closeIntertwiner p e) h
  let W₁ := indexMatrixInv (closeIntertwiner p e) h
  let E := upperCorner e
  let P := upperCorner p
  let Z := longError p e h
  have hW₁ : W₁ * W = 1 := indexMatrixInv_mul _ _
  have hZ₀ : longDefect p e = 0 := by
    rw [longDefect, hp, sub_self, zero_mul]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperCorner]
  have hF : P * W - W * E = Z := by
    simpa only [hZ₀, add_zero] using long_first_identity p e h he
  have hPE : P * W = Z + W * E := sub_eq_iff_eq_add.mp hF
  change E + W₁ * Z = W₁ * P * W
  rw [mul_assoc W₁ P W, hPE, mul_add, ← mul_assoc W₁ W E, hW₁, one_mul, add_comm]

/-- The evaluated long polynomial is an exact idempotent. -/
theorem long_idempotent (p e h : R) (hp : p * p = p) (he : e * e = e) :
    (upperCorner e + longDifference p e h) * (upperCorner e + longDifference p e h) =
      upperCorner e + longDifference p e h := by
  have hP : upperCorner p * upperCorner p = upperCorner p := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperCorner, hp]
  rw [long_conjugation p e h hp he]
  simp only [mul_assoc, ← mul_assoc (indexMatrix (closeIntertwiner p e) h),
    indexMatrix_mul_inv, one_mul, ← mul_assoc (upperCorner p), hP]

end BC4lean.SL3Z
