import ClassicalFPP.SectionFourTrivialSplitAffineAction
import ClassicalFPP.SectionFourTrivialDirection

noncomputable section

set_option quotPrecheck false

open WithConv Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (PairCharacter)

set_option autoImplicit false
set_option Elab.async false


open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance affineRealKilling (n : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance affineComplexKilling (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n m R l b : ℕ}
local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
  (d : Lemma47SplitBlock R l b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

private abbrev affineGrading : Fin n → ℝ :=
  lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d

set_option maxHeartbeats 70000 in
set_option cleanup.letToHave false in
include e d hd he in
/-- The actual enlarged normalized standard family has a common
algebraic compact realization. In this realization its Lie action is
affine, and the evaluated moving direction on the real Lie algebra is
the sum of the moving diagonal entries. -/
theorem plateauTrivialLine_affine_algebraic_action
    (D : Finset (Fin b)) (t : Lemma47SplitBlock R l b → ℂ)
    (Z : PairModule.{0} (lemma47SplitLeviPair (affineGrading e d))) :
    let t' := fun v ↦ plateauTrivialLineParameters D t v
    let N := lemma47SplitNormalizedData (affineGrading e d)
    let χ := lemma47SplitDeterminantParameters (affineGrading e d) d
    let ψ := fun v ↦ χ (t' v)
    let ζ := zeroMovingLineEvaluation (D.map (plateauTrivialLineAxis e))
    HasAffineNormalizedFamily («P» := (P).algebraicPair) N (P).preservesBracket Z ψ (χ t) ζ := by
  intro t' N χ ψ ζ
  have ht₀ : t' 0 = t := by
    funext i
    rcases i with i | (i | i) <;> simp [t', plateauTrivialLineParameters]
  have hζ (D₀ : AlgebraicGroupLieAlgebra ℂ A) : ζ ((P).inclusion D₀) = 0 := by
    have hD : (P).inclusion D₀ ∈ (P).k := by
      rw [← show (P).inclusion.range = (P).k from (P).range_eq_fixed]
      exact ⟨D₀, rfl⟩
    exact zeroMovingLineEvaluation_compact_zero (D.map (plateauTrivialLineAxis e)) ⟨_, hD⟩
  have hψ (v : ℂ) (X : lemma47OriginalSplitParabolicLie n (affineGrading e d)) :=
    plateauTrivialLine_differential e d hd he D t v X
  exact splitAffineFamily_of_parameterDifferential (affineGrading e d) d Z t t' ht₀ ζ hζ hψ

end ClassicalFPP.SectionFour
