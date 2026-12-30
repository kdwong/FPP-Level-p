import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenCoveredFactor
import ClassicalFPP.SectionSevenSource
import ClassicalFPP.SectionSevenProjectedRows

/-! The minimal residual factor in its position on the compact
Cartan of the original group. -/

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

open ClassicalFPP.SectionSix

theorem CoveredFactor.atOrigin (F : CoveredFactor D X μ η h23 D₁ r ν γ J) :
    AtOrigin D X h23 γ J := by
  cases F with
  | mk I _ _ L _ _ _ _ _ => exact .cover I L

variable {a b m n ε δ : ℕ} {α : SectionSix.Weight a} {β : SectionSix.Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₁.h)}
  {hm : m ≤ a} {hn : n ≤ b} {Q₁ : ProperThetaStableParabolic P₁ B} [Q₁.ambientPair.Presentation]
  (C₁ : BottomLayerCartan D₁ Q₁)

include C₁ in
theorem CoveredFactor.line_position
    (F : CoveredFactor D X μ (spinRows e α β) h23 D₁ r (spinRows f 0 0) γ J)
    (k : CompactRealization γ)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (h₁ : m = zeroRank α β ε δ) (h₂ : n = zeroRank β α δ ε)
    (π : TailProjection e f r hm hn) (h₀ : U.Occurs J.coaction)
    (hU : D₁.IsHighestWeight U (spinRows f 0 0))
    {allowed : CompactType A₁ → Prop} (T : RetainedTensor f α β ε δ allowed)
    (hdom : ∀ τ w z, D₁.IsHighestWeight τ (shiftedRows f w z) →
      RowChamber ε (spinCoordinate w) ∧ RowChamber δ (spinCoordinate z))
    (τ : CompactType A₁) (hτ : allowed τ) (occ : τ.Occurs J.coaction) :
    ∃ w z, LineRows α β ε δ w z ∧
      SpinPosition D X μ (spinRows e α β) (shiftedRows e w z - spinRows e α β)
        h23 γ J U τ := by
  obtain ⟨w,z,ψ,hrows,hψ,hh⟩ := retained_tensor_rows C₁ ha hb he hd h₁ h₂ π T hτ (hdom τ)
  refine ⟨w,z,hrows,?_⟩
  rw [← hh]
  exact F.position k h₀ hU occ hψ

end ClassicalFPP.SectionSeven
