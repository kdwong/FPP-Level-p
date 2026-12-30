import ClassicalFPP.SectionEightDeterminantSeries
import ClassicalFPP.SectionEightGradedCharacter
import AlgebraicFPP.SubquotientInfinitesimalCharacter

/-! The infinitesimal character passes from normalized induction to every Harish-Chandra subquotient. -/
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

include hδ hK in
theorem determinant_series_character (hS : C.IsDeterminantSeries hd K hP hr t x μ S) :
    HasInfinitesimalCharacter S.action
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)) := by
  letI := splitLeviPresentation P H K hP h₁
  obtain ⟨γ,χ,b,η,rfl,_,_,_,_,hα⟩ := hS
  exact T.graded_character (N) hd hδ (parabolic P H K hP h₁ h₂)
    γ χ ((t:ℂ)/2) x hK hα

include hδ hK in
theorem determinant_subquotient_character (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    {J : HC.{0} R.pair} (hJ : J.obj.IsSubquotient S) :
    HasInfinitesimalCharacter J.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)) :=
  subquotient_infinitesimalCharacter (P := P.pairCoordinates) (X := S) (Y := inCoordinates R J)
    hJ (C.determinant_series_character hd T hδ hK K hP hr hS)

end StarCoordinates

end ClassicalFPP.SectionEight
