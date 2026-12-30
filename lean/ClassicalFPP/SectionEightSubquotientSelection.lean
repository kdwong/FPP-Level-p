import ClassicalFPP.SectionEightRefinedSelection
import ClassicalFPP.SectionEightFirstConstituent
import ClassicalFPP.SectionEightInducedConstituent
import AlgebraicFPP.NestedNormalizedSubquotient
import AlgebraicFPP.UnitarySummandInputs

/-! Selection of a unitary factor from the extremal relative degree. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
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
  (hD : D.HasKillingNorm) (K : CompactRealization A)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
  (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)

include hD K hk p hr in
/-- A constituent at the intermediate grading supplies the prescribed
unitary factor of the coarser Levi. The complementary component is
unchanged by the relative parabolic. -/
theorem selects_of_refined_subquotient (hu : UnitarySummandInputs) (ho : StrictAnti S.val)
    (i : Fin n) (hi : |S.unitaryGrade i| = a)
    (Z : Representations.{0} Q.leviPair) (hir : Z.IsIrreducible) (hc : Z.IsHarishChandra)
    (θ : LeviCompactType F) (ξ : Module.Dual ℂ D.h) (hθ : V.IsLeviLowest Z θ ξ)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) (d : UnitaryBlockDatum p₀ q₀) (hd : d.IsValid)
    (hw : d.lowestWeight = C.componentWeight S a ξ u)
    (h : C.RefinedConstituent (Q := Q) S a Z u d) :
    C.SelectsComponent V S hg a ha Z u d hd := by
  obtain ⟨j,_⟩ := (S.componentIndex_range a ha i).mpr hi
  have hn : 0 < p₀ + q₀ := Fin.pos (finSumFinEquiv j)
  obtain ⟨A',g',_,_,_,_,P',W,T,E,std,cls⟩ := hu _ _ hn
  obtain ⟨F',_,_,Q',R',V',N,U,τ,ζ,φ,hf,hi',hc',hτ,_,he',hχ,_,hφ,hs⟩ := h
  have hshift := SectionFour.NestedNormalizedParabolicData.equality_of_shifted_equations
    V' V (C.weight S.val) ζ ξ he' he
  have hlift := N.lift_normalized_subquotient V' V (Q'.compactLevi_connected hk)
    hir hs hτ hθ hshift hχ
  have hs' := C.induced_of_constituent V S hg a ha hD K hk p hr V' N hf
    Z hir hc θ ξ hθ he U hi' hc' hlift u E std cls hd hw (by
      intro B D₀ _ _ _ _ R hR
      exact C.first_of_constituent V S hg a ha hD V' hf E R hR ho ξ he u hd hw
        U τ ζ hτ he' φ hχ hφ)
  exact C.selects_of_ordinary_summand V S hg a ha hD K hk p hr Z u d hd (hs'.ordinary hd)

end StarCoordinates

end ClassicalFPP.SectionEight
