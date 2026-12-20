import ClassicalFPP.SectionFourCentralRegularSplitBaseChange

/-! Regular split centralizers in a conjugated frame over any real algebra. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A matrix centralizing the conjugate of the regular split diagonal
centralizes the conjugate of every split direction. -/
theorem central_split_centralizer_conjugate_baseChange
    (C Cinv X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (hleft : C * Cinv = 1) (hright : Cinv * C = 1)
    (hregular : Commute X
      (C * Matrix.diagonal
        (fun i ↦ algebraMap ℝ R (centralRegularSplitWeights s hs i)) * Cinv))
    (d : centralSplitFunctions s hs) :
    Commute X
      (C * Matrix.diagonal
        (fun i ↦ algebraMap ℝ R (Sum.elim d.val (fun k ↦ -d.val k) i)) * Cinv) := by
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.diagonal (fun i ↦ algebraMap ℝ R (centralRegularSplitWeights s hs i))
  let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.diagonal (fun i ↦ algebraMap ℝ R (Sum.elim d.val (fun k ↦ -d.val k) i))
  let Y := Cinv * X * C
  have hY : Y * D = D * Y := by
    change Cinv * X * C * D = D * (Cinv * X * C)
    calc
      Cinv * X * C * D = Cinv * (X * (C * D * Cinv)) * C := by
        simp only [Matrix.mul_assoc, hright, Matrix.mul_one]
      _ = Cinv * ((C * D * Cinv) * X) * C := by rw [hregular.eq]
      _ = D * (Cinv * X * C) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C, hright,
          Matrix.one_mul]
  have hYE : Y * E = E * Y :=
    central_split_centralizer_regular_baseChange s hs Y hY d
  change X * (C * E * Cinv) = (C * E * Cinv) * X
  calc
    X * (C * E * Cinv) = C * (Y * E) * Cinv := by
      simp only [Y, Matrix.mul_assoc, ← Matrix.mul_assoc C Cinv, hleft,
        Matrix.one_mul]
    _ = C * (E * Y) * Cinv := by rw [hYE]
    _ = (C * E * Cinv) * X := by
      simp only [Y, Matrix.mul_assoc, ← Matrix.mul_assoc C Cinv, hleft,
        Matrix.one_mul, Matrix.mul_one]

end ClassicalFPP.SectionFour
