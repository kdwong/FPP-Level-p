import ClassicalFPP.SphericalActiveShiftedDiagonal
import ClassicalFPP.SphericalActiveSkewColumn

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
  (ρ : Matrix T T ℂ → Matrix T T ℂ) (h₀ : ρ 0 = 0)

private theorem upper_sum (ν : I → ℝ) (c : I → ℂ) (a : J) (X : Full) :
    (∑ b : J, normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl _)
        (diagonal (single a b 1)) * diagonalFunctional T c (single b a 1 * X)) =
      (moved (Fintype.card T) ν a.1 : ℂ) * c a.1 * X a a := by
  rw [Finset.sum_eq_single a]
  · rw [exponent_single, if_pos rfl, diagonalFunctional_row,mul_assoc]
  · intro b _ h
    rw [exponent_single,if_neg (Ne.symm h),zero_mul]
  · simp

include h₀ in
/-- The two terms are the action of the normalized upper triangular
character and the action of the compact summand, respectively. -/
theorem weighted_contraction (ν : I → ℝ) (c : I → ℂ) (X : Full) :
    (∑ a : J, ∑ b : J,
       (normalizedExponent ((Fintype.card T : ℝ)^2) ν (Equiv.refl _)
         (diagonal (single a b 1)) * diagonalFunctional T c (single b a 1 * X) +
        diagonalFunctional T c ⁅skewPart ρ (single a b 1), single b a 1 * X⁆)) =
      diagonalFunctional T
        (step (mainDiagonal (Fintype.card T) ν) (Fintype.card T) c) X := by
  rw [diagonalFunctional_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_add_distrib,upper_sum]
  simp_rw [skew_diagonal_bracket ρ h₀]
  rw [lower_entries_sum,← add_mul]
  have hs : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := cancel_shift (Fintype.card T) ν hs c a.1
  rw [Complex.ofReal_natCast] at h
  exact congrArg (· * X a a) h

end ClassicalFPP.SectionNine.ActiveBlock
