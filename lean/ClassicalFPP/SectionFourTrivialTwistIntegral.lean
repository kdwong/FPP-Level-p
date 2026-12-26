import ClassicalFPP.SectionFourTrivialMovingDeterminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Cancellation of the moving twist in the compact intertwining integral. -/

noncomputable section

open Matrix MeasureTheory

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (E : Finset (Fin n))

local notation "P" => symplecticSplitFlagParabolic (trivialLineMovingGrading E)

/-- In a factorization of a unipotent element times a compact element
into a parabolic element and a compact element within the moving
parabolic, the parabolic element has trivial moving character. -/
theorem originalMovingDeterminantTwist_eq_one_of_compact_factorization
    (v : ℂ) (w : Fin n → ℝ) (u k p l : P)
    (hu : u.val.val.BlockTriangular (fun i ↦
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i))
    (hdiag : ∀ i j : Fin n, w i = w j →
      u.val.val (.inl i) (.inl j) = if i = j then 1 else 0)
    (hk : k.val.valᵀ * k.val.val = 1) (hl : l.val.valᵀ * l.val.val = 1)
    (hfac : u * k = p * l) : originalMovingDeterminantTwist E v p = 1 := by
  have he := congrArg (originalMovingDeterminantTwist E v) hfac
  simpa only [map_mul, originalMovingDeterminantTwist_eq_one_of_fine_unipotent E v u w hu hdiag,
    originalMovingDeterminantTwist_eq_one_of_orthogonal E v k hk,
    originalMovingDeterminantTwist_eq_one_of_orthogonal E v l hl, mul_one] using he.symm

/-- A convergent compact integral whose factorization lies in the moving
parabolic is independent of the moving determinant character. -/
theorem originalMovingDeterminantTwist_integral_eq
    {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (μ : Measure Ω) (v : ℂ) (w : Fin n → ℝ) (u p l : Ω → P) (k : P)
    (hu : ∀ a, (u a).val.val.BlockTriangular (fun i ↦
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i))
    (hdiag : ∀ a, ∀ i j : Fin n, w i = w j →
      (u a).val.val (.inl i) (.inl j) = if i = j then 1 else 0)
    (hk : k.val.valᵀ * k.val.val = 1) (hl : ∀ a, (l a).val.valᵀ * (l a).val.val = 1)
    (hfac : ∀ a, u a * k = p a * l a) (f : Ω → W) :
    (∫ a, (originalMovingDeterminantTwist E v (p a) : ℂ) • f a ∂μ) = ∫ a, f a ∂μ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  change (originalMovingDeterminantTwist E v (p a) : ℂ) • f a = f a
  rw [originalMovingDeterminantTwist_eq_one_of_compact_factorization E v w (u a) k (p a) (l a)
    (hu a) (hdiag a) hk (hl a) (hfac a), Units.val_one, one_smul]

end ClassicalFPP.SectionFour
