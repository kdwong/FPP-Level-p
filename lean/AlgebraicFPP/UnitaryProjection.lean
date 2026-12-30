import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.LeviExterior
import AlgebraicFPP.UnitaryPositions

/-! The projection of a compact highest weight determines the
positions of the positive block, for either central character. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3450
set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP

variable {a b ε δ : ℕ} {α : SectionSix.Weight a} {β : SectionSix.Weight b} {v : FullIndex a b ε δ → ℝ}
  {A₀ g₀ A₂ g₂ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {h23 : ABPTV.Theorem23Statement P}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ)
  (real₂ : CompactRealization γ₂) (irr : W.IsIrreducible)
  (κ : Dual ℂ D.h)

include hμ real₂ irr in
theorem SectionSix.PositiveChain.located_of_product_projection (T : PositiveChain α β ε δ v)
    (hη : I.weight = integralRows e α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (hp : FirstProjection (A₁ := T.A) (A₂ := A₂) C (L.compactLift)
      (I.selectedLevi h23).lowestWeight
      (orthogonalUnitaryWeight e T.rows.top T.rows.bottom T.d.lowestWeight + κ))
    (hw : ∀ {σ : CompactType A₂} {ξ} (S : ExteriorCartan C L.compact.coordinates σ ξ),
      (∀ Y, S.lift Y = L.compactLift Y) →
        S.UnitaryWeights T.F e T.rows.top T.rows.bottom κ) :
    T.Located e X μ h23 := by
  let Z := I.selectedLevi h23
  obtain ⟨σ,occ,S,hs⟩ := L.exterior C real₁ real₂ Z.lowestType
    Z.lowest.1 Z.lowest.2.1 hp
  exact SectionSix.PositiveChain.located_of_product (h23 := h23) I hμ real₂ irr σ occ κ T hη real₁ L S (hw S hs)

include hμ real₂ irr in
theorem SectionSeven.Chain.located_of_cover_projection (T : Chain α β ε δ v)
    (hη : I.weight = spinRows e α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (h₁ : ∀ e : ℂ ⊗[ℝ] T.A, e * e = e → e = 0 ∨ e = 1)
    (h₂ : ∀ e : ℂ ⊗[ℝ] A₂, e * e = e → e = 0 ∨ e = 1)
    (i₁ : Function.Injective T.pair.inclusion) (i₂ : Function.Injective P₂.inclusion)
    (hp : FirstProjection (A₁ := T.A) (A₂ := A₂) C (L.compactLift C h₁ h₂ i₁ i₂)
      (I.selectedLevi h23).lowestWeight
      (orthogonalUnitaryWeight e T.rows.top T.rows.bottom T.d.lowestWeight + κ))
    (hw : ∀ {σ : CompactType A₂} {ξ} (S : ExteriorCartan C L.map.coordinates σ ξ),
      (∀ Y, S.lift Y = L.compactLift C h₁ h₂ i₁ i₂ Y) →
        S.UnitaryWeights T.F e T.rows.top T.rows.bottom κ) :
    T.Located e X μ h23 := by
  let Z := I.selectedLevi h23
  obtain ⟨σ,occ,S,hs⟩ := L.exterior C h₁ h₂ i₁ i₂ real₁ real₂ Z.lowestType
    Z.lowest.1 Z.lowest.2.1 hp
  exact SectionSeven.Chain.located_of_cover (h23 := h23) I hμ real₂ irr σ occ κ T hη real₁ L S (hw S hs)

end ClassicalFPP
