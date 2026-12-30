import SharedGK.Modules.Basic
import AlgebraicFPP.HCTerminalTransfer
import ClassicalFPP.SectionThreeSignatureTransfer

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u w
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

namespace SectionThree

variable {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- Lemma 3.5. Positive block contents and the terminal root
inequalities suffice. No average over an enumeration of the spectrum
is required, so repetitions are harmless. -/
theorem TerminalUnitaryChain.positive_of_terminal
    {b : (I.selectedLevi h23).LeviForm} {n : ℕ}
    {s : Fin (n + 1) → ℝ} (T : TerminalUnitaryChain I h23 b s)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate)
    (hb : b.toForm.Nondegenerate) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (hc : ∀ k, 0 < (T.datum.block k).content)
    (hn : ∀ i, s i ≠ 0) (ht : ∀ i j, i ≠ j → 1 < |s i| + |s j|) :
    ∀ i, 0 < s i := by
  obtain ⟨x,hx,hpos⟩ := T.datum.exists_positive_spectral_coordinate
    T.valid T.fundamental.1 hc
  obtain ⟨i,rfl⟩ := (T.spectrum x).mp hx
  exact ClassicalFPP.SectionThree.terminal_chain_positive s hn ht
    (TerminalUnitaryChain.steps_le_one I h23 T HX hHX hb hXpos) ⟨i,hpos⟩

end SectionThree
end ClassicalFPP.ABPTV
