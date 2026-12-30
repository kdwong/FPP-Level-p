import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenCoveredPosition
import ClassicalFPP.SectionSevenProductDescent
import ClassicalFPP.SectionSevenProductComparison
import ClassicalFPP.SectionSevenCoverCartan

/-! Compact Cartan coordinates for the transfer from a selected
Levi product on a covering group. The same exterior highest vector
is used throughout. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {A₀ A₁ B g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{0} ρP.pair} {μ : CompactType A₀} {η : Dual ℂ D.h}
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] {D₁ : CompactWeightData P₁} {U τ : CompactType A₁}
  {γ : PairConjugation P₁.pairCoordinates} {J : Representations.{0} P₁.pairCoordinates}
  {h23 : ABPTV.Theorem23Statement P} {r : D.h →ₗ[ℂ] D₁.h}
  {ν ψ : Dual ℂ D₁.h}

/-- Identification of the inducing module and the Cartan of the
first factor. The exterior compact weight is determined by the
lowest weight and the given projection. -/
inductive CoveredFactor (D : CompactWeightData P) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) (η : Dual ℂ D.h) (h23 : ABPTV.Theorem23Statement P)
    (D₁ : CompactWeightData P₁) (r : D.h →ₗ[ℂ] D₁.h) (ν : Dual ℂ D₁.h)
    (γ : PairConjugation P₁.pairCoordinates) (J : Representations.{0} P₁.pairCoordinates) : Prop where
  | mk {B A₂ g₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing g₂] [LieAlgebra ℂ g₂] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
      {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
      (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hη : I.weight = η)
      (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
        γ γ₂ (I.selectedLevi h23).inducing J W)
      (real : CompactRealization γ₂) (irr : W.IsIrreducible)
      (σ : CompactType A₂) (occ : σ.Occurs W.coaction)
      (cartan : CoverCartan C D₁ L.map.coordinates r σ
        ((I.selectedLevi h23).lowestWeight - ν.comp r))

/-- An occurring compact type on the residual factor gives a type
of the original Levi with exactly the pulled-back weight change. -/
theorem CoveredFactor.position (F : CoveredFactor D X μ η h23 D₁ r ν γ J)
    (k : CompactRealization γ) (h₀ : U.Occurs J.coaction) (hU : D₁.IsHighestWeight U ν)
    (hτ : τ.Occurs J.coaction) (hψ : D₁.IsHighestWeight τ ψ) :
    SpinPosition D X μ η ((ψ - ν).comp r) h23 γ J U τ := by
  cases F with
  | mk I hμ hη L real irr σ occ S =>
    obtain ⟨T,_,hT⟩ := L.product_type k real hτ occ
    obtain ⟨U',_,hU'⟩ := L.product_type k real h₀ occ
    have hu := S.tensor_highest hU L.map.injective U' hU'
    have hu' : ν.comp r + ((I.selectedLevi h23).lowestWeight - ν.comp r) =
        (I.selectedLevi h23).lowestWeight := by abel
    rw [hu'] at hu
    refine .cover I hμ hη L real irr σ occ T ?_ hT ?_
    · exact same_lifted_product hu (I.selectedLevi h23).lowest.2.1 hU'
    have ht := S.tensor_highest hψ L.map.injective T hT
    have he : ψ.comp r + ((I.selectedLevi h23).lowestWeight - ν.comp r) =
        (I.selectedLevi h23).lowestWeight + (ψ - ν).comp r := by
      rw [LinearMap.sub_comp]
      abel
    rwa [he] at ht

end ClassicalFPP.SectionSeven
