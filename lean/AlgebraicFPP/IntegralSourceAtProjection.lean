import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectionSigns
import AlgebraicFPP.IntegralCutGrading
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.IntegralWholeSource
import AlgebraicFPP.IntegralSourceProper
import AlgebraicFPP.IntegralWholeNonzero
import AlgebraicFPP.IntegralSourceFamily
import AlgebraicFPP.IntegralSourceOnLevi

/-! Restriction of the chosen weight and the fine representative at the integral cut. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1680000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)


open SectionSeven CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


open IntegralCut


include hε hδ hpos hX hlow in
theorem integral_sources_nonzero
    {h23 : ABPTV.Theorem23Statement P}
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hp : HasSignatureAction P)
  (T : SpinTorus D (B₀)) (hN : D.HasKillingNorm)
  (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
  (Λ : Q.C.DominantRealParameter)
  (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hnz : ¬ ∀ i, integralContents α β ε δ i = 0)
    {ψ : Dual ℂ Q.C.h}
    (sel : C.SelectedAtProjection X h23 μ (integralRows (e₀) α β)
      (integralContentWeight (e₀) α β ε δ) ψ) :
    IntegralSources P hθ D hD s h23 α β X μ
      (fun i ↦ ((e₁).repr ψ i).re) := by
  intro r t hr ht _ _ _ _ supp
  by_cases hc : r < a ∨ t < b
  · exact integral_source_proper P hθ D Q C hD hε hδ hpos hX hlow s hr ht
      K hp T hN hμ Λ hχ supp hc sel
  have ha : r = a := by omega
  have hb : t = b := by omega
  subst r t
  exact integral_source_whole_nonzero P hθ D Q C hD hε hδ hpos hX hlow s
    K hp T hN hμ Λ hχ hnz sel

#print axioms integral_sources_nonzero
end ClassicalFPP.SectionSix
