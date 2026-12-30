import ClassicalFPP.SphericalShiftedTriangle
import ClassicalFPP.SphericalActiveDiagonalFunctional
import AlgebraicFPP.SphericalShift

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


open Triangular
variable [Nonempty T]

/-- On an upper matrix unit only a diagonal entry contributes to the
normalized exponent. -/
theorem exponent_single (ν : I → ℝ) (a b : J) :
    normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl _) (diagonal (single a b 1)) =
      if a = b then (moved (Fintype.card T) ν a.1 : ℂ) else 0 := by
  let c (i : I) : ℂ := ((ν i + (Fintype.card T : ℝ)^2 * ((n : ℝ)/2 - i.val) : ℝ) : ℂ)
  have he (X : Full) : normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl _)
      (diagonal X) = diagonalFunctional T c X / (Fintype.card T : ℂ) := by
    rw [diagonalFunctional_blocks, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * ((∑ t : T, X (i,t) (i,t)) / (Fintype.card T : ℂ)) = _
    rw [mul_div_assoc]
  rw [he,diagonalFunctional_single]
  split
  · simp only [c,moved,Complex.ofReal_div,Complex.ofReal_natCast]
  · rw [zero_div]

theorem diagonalFunctional_row (c : I → ℂ) (a : J) (X : Full) :
    diagonalFunctional T c (single a a 1 * X) = c a.1 * X a a := by
  rw [diagonalFunctional_apply,Finset.sum_eq_single a]
  · rw [Matrix.single_mul_apply_same,one_mul]
  · intro b _ h
    rw [Matrix.single_mul_apply_of_ne (c := (1 : ℂ)) a a b b h X, mul_zero]
  · simp

theorem lower_entries_sum (c : I → ℂ) (a : J) (z : ℂ) :
    (∑ b : J, if b.1 < a.1 then (c a.1 - c b.1) * z else 0) =
      ((Fintype.card T : ℂ) * ∑ j ∈ Finset.Iio a.1, (c a.1 - c j)) * z := by
  rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

end ClassicalFPP.SectionNine.ActiveBlock
