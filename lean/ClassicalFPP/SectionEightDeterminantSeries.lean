import ClassicalFPP.SectionEightSplitLine
import ClassicalFPP.OrdinaryLineLift

/-! The ordinary series attached to a doubled compact determinant exponent. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
local notation "A₁" => ℂ ⊗[ℝ] A

/-- Normalized induction from the full stabilizer of the split
grading. The line restricts to the given determinant character, with
exponent $t/2$, and the inducing differential includes the half-trace. -/
def IsDeterminantSeries (t : ℤ) (x : Fin (r+1) → ℝ) (μ : CompactType A)
    (S : Representations.{0} P.pairCoordinates) : Prop :=
  letI := splitLeviPresentation P H K hP h₁
  ∃ (γ : PairCharacter L₀) (χ : PairCharacter (Q).parabolicPair)
    (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (A₁)),
    S = ((N).parameterFunctor χ P.preservesBracket).obj γ.line ∧
    (χ.value : B) = 1 ∧ (γ.value : B) = u₀ (η : A₁) ∧
    (∀ (p : (A₁) →ₐ[ℂ] ℂ) v, b (atPoint p μ.action v) = p (η : A₁) * b v) ∧
    (∀ d, C.determinantTrace ((t:ℂ)/2) (P.inclusion d) = tangentFunctional (A₁) d (η : A₁)) ∧
    ∀ Y : (Q).parabolic, (N).lineExponent γ.line γ.coordinate χ Y =
      splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd ((t:ℂ)/2) Y.val

end StarCoordinates

end ClassicalFPP.SectionEight
