import ClassicalFPP.SectionEightComponentMatrixCover
import AlgebraicFPP.OrdinaryUnitaryComparison
import AlgebraicFPP.UnitaryLieSelection

/-! Passage from the ordinary unitary constituent to the connected real factor without a separately chosen determinant character. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a
local notation "y₁" => (fun i : Fin p₀ ↦ (finSumFinEquiv (Sum.inl i : Fin p₀ ⊕ Fin q₀)))
local notation "y₂" => (fun j : Fin q₀ ↦ (finSumFinEquiv (Sum.inr j : Fin p₀ ⊕ Fin q₀)))
local notation "θ" => complexificationLieEquiv (CartanPair.theta P)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha
local notation "U₁" => CompactFactor.summandTangents Q (StarCoordinates.phi C) (Π₁)
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "B₁" => ℂ ⊗[ℝ] A₁
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (B₁)
local notation "r₁" => CompactFactor.restrict (U₁)
open ABPTV RationalComodule
namespace StarCoordinates
open SectionSeven
variable [P.pairCoordinates.Presentation] [Nontrivial (Fin n)]

include hD in
theorem component_ordinary_selection (K : CompactRealization A)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix)
    (M : GKCoordinates (B₁) (L₀)) [R' : M.Presentation]
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (r₁) t))
    (γ : PairConjugation M) (hγ : ∀ x, (γ.lie x).val = σ x.val)
    (hpts : SectionFive.CompactRealization γ)
    (Y : Representations.{0} M) (hY : Y.IsIrreducible)
    (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid)
    (h : OrdinaryUnitaryComparison (f₁) u B hB Y) :
    UnitaryFactorSelection γ (f₁) u B hB Y := by
  obtain ⟨A',g',i,j,k,l,P',R₀,T,E,std,inputs,hm,ht⟩ := h
  obtain ⟨L,he⟩ := C.component_cover hD V S hg a ha K hk p hr M hi γ hγ E
  exact E.selection_of_lie_comparison (f₁) u B Y hY hB std inputs hm L he
    (generated_connected (U₁)) hpts ht

end StarCoordinates

end ClassicalFPP.SectionEight
