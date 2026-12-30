import ClassicalFPP.SectionEightDeterminantSeries

/-! The normalized inducing line and its prescribed exponents. -/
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
variable {μ : CompactType A} {t : ℤ} {x : Fin (r+1) → ℝ}
  {S : Representations.{0} P.pairCoordinates}

/-- To prove a property of the full normalized series, it suffices to
prove it on induction of an arbitrary line with the prescribed character
and split exponents. -/
theorem determinant_series_induction
    (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    (p : Representations.{0} P.pairCoordinates → Prop)
    (hp : letI := splitLeviPresentation P H K hP h₁
      ∀ (γ : PairCharacter L₀) (χ : PairCharacter (Q).parabolicPair)
        (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (A₁)),
        (χ.value : B) = 1 → (γ.value : B) = u₀ (η : A₁) →
        (∀ (a : (A₁) →ₐ[ℂ] ℂ) v, b (atPoint a μ.action v) = a (η : A₁) * b v) →
        (∀ Y : (Q).parabolic, (N).lineExponent γ.line γ.coordinate χ Y =
          splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd ((t:ℂ)/2) Y.val) →
        p (((N).parameterFunctor χ P.preservesBracket).obj γ.line)) :
    p S := by
  letI := splitLeviPresentation P H K hP h₁
  exact Exists.elim hS fun γ h ↦ Exists.elim h fun χ h ↦
    Exists.elim h fun b h ↦ Exists.elim h fun η a ↦
      Eq.mpr (congrArg p a.1) (hp γ χ b η a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2)

end StarCoordinates

end ClassicalFPP.SectionEight
