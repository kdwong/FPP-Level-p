import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialCompactAffineReference

noncomputable section

set_option quotPrecheck false

open WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 175000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance referenceRealKilling (n : ℕ) :
    LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance referenceComplexKilling (n : ℕ) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

/-- Evaluation at compact points yields a positive reference form for
an affine family of normalized ordinary inductions. -/
theorem hasNormalizedCompactReference_of_affine
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData (P).pairCoordinates L)
    (Z : Representations.{0} L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (ψ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (D : Finset (Fin n))
    (hAffine : HasAffineNormalizedFamily N (P).preservesBracket Z ψ χ
      (zeroMovingLineEvaluation D))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ (P).inclusion.range.toSubmodule = ⊤) :
    let S := (N.parameterFunctor χ (P).preservesBracket).obj Z
    let Y := fun v ↦ (N.parameterFunctor (ψ v) (P).preservesBracket).obj Z
    HasOriginalCompactReference (n := n) S Y
      (N.parameterEvaluation (P).preservesBracket χ Z)
      (fun v ↦ N.parameterEvaluation (P).preservesBracket (ψ v) Z) := by
  intro S Y
  let ε₀ : S.V →ₗ[ℂ] Z.V := N.parameterEvaluation (P).preservesBracket χ Z
  let ε (v : ℂ) : (Y v).V →ₗ[ℂ] Z.V :=
    N.parameterEvaluation (P).preservesBracket (ψ v) Z
  have hsep (z : S.V) (hz : ∀ k : K, ε₀ (atPoint (s k).ofConv S.coaction z) = 0) : z = 0 :=
    N.parameterEvaluation_orbit_separating_of_points (P).preservesBracket Z χ
      s (compactOriginalRealPoints_separating_family n) hspan z hz
  have hAff : HasAffineAlgebraicAction S Y ε₀ ε (zeroMovingLineEvaluation D) := hAffine
  exact hasOriginalCompactReference_of_affine S Y ε₀ ε D hAff hsep

end ClassicalFPP.SectionFour
