import ClassicalFPP.SectionFourTwoLineRotation
import ClassicalFPP.RetainedTypeATriangularOrthogonalIntersection

/-! The compact extensions of the two line parities in the actual orthogonal group. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix

namespace ClassicalFPP.SectionFour

set_option autoImplicit false
set_option quotPrecheck false

local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "C₂" => (typeAUpperTriangularSubgroup (Fin 2)).comap (K₂).subtype
local notation "W₂" => Fin 2 → ℂ
local notation "r" => twoLineCompactRotation

private def twoLineDetPower (a : ℕ) : K₂ →* ℂ where
  toFun k := (k.val.val.det : ℂ) ^ a
  map_one' := by
    change (((1 : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ a) = 1
    simp
  map_mul' k l := by
    change (((k.val.val * l.val.val).det : ℂ) ^ a) =
      (k.val.val.det : ℂ) ^ a * (l.val.val.det : ℂ) ^ a
    rw [Matrix.det_mul, Complex.ofReal_mul, mul_pow]

private theorem twoLineDetPower_rotation (a : ℕ) (t : ℝ) :
    twoLineDetPower a (r t) = 1 := by
  change ((r t).val.val.det : ℂ) ^ a = 1
  rw [twoLineCompactRotation_defining_matrix, (sl2Rotation t).property]
  simp

/-- If the two line exponents agree, their compact extension is the
corresponding determinant power of the real orthogonal group. -/
def twoLineEvenCoefficient (a : ℕ) : Representation ℂ K₂ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (twoLineDetPower a)

private def twoLineComplexMatrix : K₂ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun k := k.val.val.map Complex.ofRealHom
  map_one' := Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
  map_mul' _ _ := Matrix.map_mul (f := Complex.ofRealHom)

/-- For opposite parities, the two ordered line characters extend together
to the determinant twist of the complexified defining representation. -/
def twoLineOddCoefficient (a : ℕ) : Representation ℂ K₂ W₂ where
  toFun k := twoLineDetPower a k • Matrix.toLinAlgEquiv' (twoLineComplexMatrix k)
  map_one' := by simp
  map_mul' k l := by
    rw [map_mul, map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem twoLineEvenCoefficient_rotation (a : ℕ) (t : ℝ) (w : ℂ) :
    twoLineEvenCoefficient a (r t) w = w := by
  change twoLineDetPower a (r t) • w = w
  rw [twoLineDetPower_rotation, one_smul]

theorem twoLineOddCoefficient_halfTurn (a : ℕ) (w : W₂) :
    twoLineOddCoefficient a (r Real.pi) w = -w := by
  have h : twoLineComplexMatrix (r Real.pi) = -1 := by
    change (r Real.pi).val.val.map Complex.ofRealHom = _
    rw [twoLineCompactRotation_defining_matrix, sl2Rotation_pi]
    change (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom = _
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  change (twoLineDetPower a (r Real.pi) •
    Matrix.toLinAlgEquiv' (twoLineComplexMatrix (r Real.pi))) w = -w
  rw [twoLineDetPower_rotation, one_smul, h, map_neg, map_one]
  rfl

private theorem twoLineDiagonal (c : C₂) : c.val.val.val.IsDiag :=
  ((mem_typeATriangularOrthogonalInf_iff c.val.val).mp ⟨c.property, c.val.property⟩).1

private theorem twoLineDetPower_diagonal (a : ℕ) (c : C₂) :
    twoLineDetPower a c.val =
      (c.val.val.val 0 0 : ℂ) ^ a * (c.val.val.val 1 1 : ℂ) ^ a := by
  change (c.val.val.val.det : ℂ) ^ a = _
  rw [← (twoLineDiagonal c).diagonal_diag, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_mul, mul_pow]

/-- The determinant extension restricts to the product of the original
sign characters, with the same exponent on both lines. -/
theorem twoLineEvenCoefficient_diagonal (a : ℕ) (c : C₂) (w : ℂ) :
    twoLineEvenCoefficient a c.val w =
      ((c.val.val.val 0 0 : ℂ) ^ a * (c.val.val.val 1 1 : ℂ) ^ a) * w := by
  change twoLineDetPower a c.val * w = _
  rw [twoLineDetPower_diagonal]

/-- Each coordinate of the odd extension restricts to the ordered sign
character with its exponent increased by one on that coordinate. -/
theorem twoLineOddCoefficient_diagonal (a : ℕ) (c : C₂) (w : W₂) (i : Fin 2) :
    twoLineOddCoefficient a c.val w i =
      ((c.val.val.val 0 0 : ℂ) ^ (a + if i = 0 then 1 else 0) *
        (c.val.val.val 1 1 : ℂ) ^ (a + if i = 1 then 1 else 0)) * w i := by
  have h : twoLineComplexMatrix c.val =
      Matrix.diagonal (fun j ↦ (c.val.val.val j j : ℂ)) := by
    ext j k
    change (c.val.val.val j k : ℂ) = _
    by_cases hjk : j = k
    · subst k
      simp
    · rw [(twoLineDiagonal c) hjk]
      simp [hjk]
  change (twoLineDetPower a c.val •
    Matrix.toLinAlgEquiv' (twoLineComplexMatrix c.val)) w i = _
  rw [LinearMap.smul_apply, Pi.smul_apply, Matrix.toLinAlgEquiv'_apply, h,
    Matrix.mulVec_diagonal, twoLineDetPower_diagonal]
  fin_cases i <;> simp [pow_succ] <;> ring

private theorem twoLineOddCoefficient_rotation_apply (a : ℕ) (t : ℝ) (w : W₂) :
    twoLineOddCoefficient a (r t) w =
      ![(Real.cos t : ℂ) * w 0 + (Real.sin t : ℂ) * w 1,
        -(Real.sin t : ℂ) * w 0 + (Real.cos t : ℂ) * w 1] := by
  change (twoLineDetPower a (r t) •
    Matrix.toLinAlgEquiv' (twoLineComplexMatrix (r t))) w = _
  rw [twoLineDetPower_rotation, one_smul, Matrix.toLinAlgEquiv'_apply]
  change ((r t).val.val.map Complex.ofRealHom) *ᵥ w = _
  rw [twoLineCompactRotation_defining_matrix]
  ext i
  fin_cases i <;> simp [sl2Rotation, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]

/-- The actual defining representation on the two-line block is the sum
of the circle characters of weights one and minus one. -/
theorem twoLineOddCoefficient_circleWeights (a : ℕ) (w : W₂) :
    ∃ p n : W₂, w = p + n ∧
      (∀ t : ℝ, twoLineOddCoefficient a (r t) p =
        Complex.exp ((t : ℂ) * Complex.I) • p) ∧
      ∀ t : ℝ, twoLineOddCoefficient a (r t) n =
        Complex.exp ((-(t : ℂ)) * Complex.I) • n := by
  let vp : W₂ := ![1, Complex.I]
  let vn : W₂ := ![1, -Complex.I]
  let cp : ℂ := (w 0 - Complex.I * w 1) / 2
  let cn : ℂ := (w 0 + Complex.I * w 1) / 2
  have hp (t : ℝ) : twoLineOddCoefficient a (r t) vp =
      Complex.exp ((t : ℂ) * Complex.I) • vp := by
    rw [twoLineOddCoefficient_rotation_apply, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ext i
    fin_cases i <;> simp [vp, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]
  have hn (t : ℝ) : twoLineOddCoefficient a (r t) vn =
      Complex.exp ((-(t : ℂ)) * Complex.I) • vn := by
    rw [twoLineOddCoefficient_rotation_apply, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ext i
    fin_cases i <;> simp [vn, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]
  refine ⟨cp • vp, cn • vn, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [vp, vn, cp, cn, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]
  · intro t
    rw [map_smul, hp, smul_comm]
  · intro t
    rw [map_smul, hn, smul_comm]

/-- The product of the two original line sign characters, with prescribed
exponents in the original coordinate order. -/
def twoLineDiagonalSignCharacter (a b : ℕ) : C₂ →* ℂ where
  toFun c := (c.val.val.val 0 0 : ℂ) ^ a * (c.val.val.val 1 1 : ℂ) ^ b
  map_one' := by
    change (((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ a) *
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ^ b) = 1
    simp
  map_mul' c d := by
    have h (i : Fin 2) : (c * d).val.val.val i i = c.val.val.val i i * d.val.val.val i i := by
      change (c.val.val.val * d.val.val.val) i i = _
      calc
        _ = (Matrix.diagonal (Matrix.diag c.val.val.val) * d.val.val.val) i i := by
          rw [(twoLineDiagonal c).diagonal_diag]
        _ = _ := Matrix.diagonal_mul _ _ _ _
    change ((c * d).val.val.val 0 0 : ℂ) ^ a * ((c * d).val.val.val 1 1 : ℂ) ^ b = _
    rw [h, h, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow, mul_pow]
    ring

/-- The one-dimensional inducing representation on the original compact
intersection, with the two line exponents in the stated order. -/
def twoLineDiagonalCoefficient (a b : ℕ) : Representation ℂ C₂ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (twoLineDiagonalSignCharacter a b)

theorem twoLineDiagonalCoefficient_apply (a b : ℕ) (c : C₂) (w : ℂ) :
    twoLineDiagonalCoefficient a b c w =
      ((c.val.val.val 0 0 : ℂ) ^ a * (c.val.val.val 1 1 : ℂ) ^ b) * w := rfl

theorem twoLineEvenCoefficient_restrict (a : ℕ) :
    (twoLineEvenCoefficient a).comp (C₂).subtype = twoLineDiagonalCoefficient a a := by
  apply MonoidHom.ext
  intro c
  exact LinearMap.ext (twoLineEvenCoefficient_diagonal a c)

/-- Restriction of the odd extension identifies the two prescribed ordered
inducing characters by evaluation on the respective coordinates. -/
def twoLineOddCoefficient_restrict (a : ℕ) :
    Representation.Equiv ((twoLineOddCoefficient a).comp (C₂).subtype)
      ((twoLineDiagonalCoefficient (a + 1) a).prod (twoLineDiagonalCoefficient a (a + 1))) :=
  Representation.Equiv.mk (LinearEquiv.finTwoArrow ℂ ℂ) (by
    intro c
    apply LinearMap.ext
    intro w
    apply Prod.ext
    · change twoLineOddCoefficient a c.val w 0 =
        twoLineDiagonalCoefficient (a + 1) a c (w 0)
      rw [twoLineDiagonalCoefficient_apply]
      simpa using twoLineOddCoefficient_diagonal a c w 0
    · change twoLineOddCoefficient a c.val w 1 =
        twoLineDiagonalCoefficient a (a + 1) c (w 1)
      rw [twoLineDiagonalCoefficient_apply]
      simpa using twoLineOddCoefficient_diagonal a c w 1)

theorem twoLineOddCoefficient_quarterInverse (a : ℕ) (w : W₂) :
    twoLineOddCoefficient a (r (Real.pi / 2))⁻¹ w = ![-w 1, w 0] := by
  have h (t : ℝ) : r (-t) = (r t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← twoLineCompactRotation_geometry.2.2.1, neg_add_cancel,
      twoLineCompactRotation_geometry.2.1]
  rw [← h, twoLineOddCoefficient_rotation_apply, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

end ClassicalFPP.SectionFour
