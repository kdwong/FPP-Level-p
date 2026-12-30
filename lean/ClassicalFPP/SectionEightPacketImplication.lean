import ClassicalFPP.SectionEightUnitaryPacket

/-! Passage between criteria on an oriented unitary summand of a relative packet. -/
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

variable [P.pairCoordinates.Presentation]
    {test test' : ∀ (F : Type) (_ : CommRing F) (_ : HopfAlgebra ℂ F)
      (Q : ProperThetaStableParabolic P F) (_ : Q.ambientPair.Presentation)
      (V : BottomLayerCartan D Q) (S : Sites (Fin n)),
      V.compactGrading = C.diagonalElement S.unitaryGrade →
      ∀ a : ℝ, 0 < a → Representations.{0} Q.leviPair → ℝ →
      ∀ B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
        (contentLevelIndexSet S.unitaryGrade (-a)).card, B.IsValid → Prop}

theorem UnitaryPacketRule.imp (H : C.UnitaryPacketRule test)
    (h : ∀ (F : Type) [i : CommRing F] [l : HopfAlgebra ℂ F]
      (Q : ProperThetaStableParabolic P F) [R : Q.ambientPair.Presentation]
      (V : BottomLayerCartan D Q) (S : Sites (Fin n))
      (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
      (a : ℝ) (ha : 0 < a) (Z : Representations.{0} Q.leviPair) (u : ℝ)
      (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
        (contentLevelIndexSet S.unitaryGrade (-a)).card) (hB : B.IsValid),
      test F i l Q R V S hg a ha Z u B hB → test' F i l Q R V S hg a ha Z u B hB) :
    C.UnitaryPacketRule test' := by
  intro m hm hp F' F i j k l Q' R' Q R U V N
  dsimp only
  intro hf hg T Z φ θ ξ hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch
  exact h F Q V _ hg a ha Z _ B hB (H (m := m) (hm := hm) (hp := hp) U V N
    hf hg T Z φ θ ξ hT hφ hreal hZ hi hc hb h₀ hξ a ha w hw B hB hwt hch)

end StarCoordinates

end ClassicalFPP.SectionEight
