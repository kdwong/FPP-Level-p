import ClassicalFPP.SectionEightComponentRestriction
import ClassicalFPP.SectionEightComponentRestrictionLowest
import ClassicalFPP.SectionEightComponentFirstQuotient
import ClassicalFPP.SectionEightComponentNestedSeries
import ClassicalFPP.SectionEightComponentParabolic
import AlgebraicFPP.UnitaryRealBlock
import AlgebraicFPP.InducedUnitarySummand

/-! Selection in the ordinary unitary series by relative induction. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "Π₁" => Sites.componentSupport S a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "U₂" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha

variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]
  (hD : D.HasKillingNorm) (K : CompactRealization A)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)
variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} [Q'.ambientPair.Presentation]
  (V' : BottomLayerCartan D Q') (N₀ : NestedNormalizedParabolicData Q' Q)
  {B D₀ : Type} [CommRing B] [HopfAlgebra ℝ B] [CommRing D₀] [HopfAlgebra ℂ D₀]

include hD K hk p hr in
/-- Relative induction produces the ordinary unitary subquotient with
the prescribed lowest weight once the principal quotient on the first
summand of the finer Levi is known. -/
theorem induced_of_first
    (hf : V'.compactGrading = C.diagonalElement (S.componentGrade a))
    (Z : Representations.{0} Q.leviPair) (hi : Z.IsIrreducible) (hc : Z.IsHarishChandra)
    (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h) (hθ : V.IsLeviLowest Z θ ξ)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (U : Representations.{0} Q'.leviPair) (hi' : U.IsIrreducible) (hc' : U.IsHarishChandra)
    (hs : Representations.IsSubquotient Z
      ((N₀.relative.rightInductionFunctor Q.levi_preservesBracket N₀.relative.degree).obj U))
    (u : ℝ) {T : UnitarySignatureContext P' p₀ q₀} (E : UnitaryMatrixCoordinates T)
    (std : E.IsStandard) (cls : E.ClassificationRules)
    {d : UnitaryBlockDatum p₀ q₀} (hd : d.IsValid)
    (hw : d.lowestWeight = C.componentWeight S a ξ u)
    (hq : ∀ {B D₀ : Type} [CommRing B] [HopfAlgebra ℝ B] [CommRing D₀] [HopfAlgebra ℂ D₀]
      (R : E.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D₀)
      (hR : C.ComponentParabolic V S hg a ha E R Q'),
      C.ComponentFirstQuotient V S hg a ha V' hf E R hR u U) :
    InducedUnitarySummand (f₁) (C.componentInclusion (Q := Q) S a) Z u d := by
  obtain ⟨B,D₀,_,_,_,_,R,hB⟩ := std.real_coordinates hd
  have hR := C.component_parabolic V S hg a ha V' hf ξ he u E hd hw R
  have hU := C.principal_of_first V S hg a ha hD K hk V' hf E R hR u U hi' hc' (hq R hR)
  obtain ⟨X,hX,_,J,hJ,hj⟩ := C.exists_component_map V S hg a ha hD K hk p hr
    Z hi hc θ ξ hθ he u E std.1 d.lowestWeight hw hd.2.2.2.2.2.2
  have hs' := C.series_of_component_map V S hg a ha hD K hk p hr V' N₀
    Z hi hc U hs u E hd R hB hR hU X hX J hJ hj
  have hl := C.lowest_of_component_map V S hg a ha hD K hk p hr
    Z hi hc θ ξ hθ he u E std.1 X hX J hJ hj
  rw [← hw] at hl
  exact ⟨A',g',_,_,_,_,P',_,T,E,X,std,cls.summand std,hX,hs',hl,J,hJ,hj⟩

end StarCoordinates

end ClassicalFPP.SectionEight
