import SharedGK.Modules.Basic
import AlgebraicFPP.Lemma33
import AlgebraicFPP.ZeroChainContents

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

namespace UnitarySignatureContext

variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P' : GKCoordinates (ℂ ⊗[ℝ] A) g} [P'.Presentation] {p q : ℕ} (F : UnitarySignatureContext P' p q)
  {C : BottomLayerCartan D Q} {X : HC.{u} R.pair} (I : BottomLayerInput C X)
  (h23 : Theorem23Statement P) (b : (I.selectedLevi h23).LeviForm)

/-- Lemma 3.3(b). The origin is adjoined to the chain. Only interior
witnesses in the gap and exterior witnesses based at a block reaching
the upper endpoint are tested. -/
theorem lemma33b
    (M : UnitaryMatrixCoordinates F) (hM : M.IsStandard)
    (h32 : StandardUnitaryTheorem32Statement (p := p) (q := q) P')
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (ha : ∀ x ∈ d.spectrum, |x| ≤ ℓ ∨ h ≤ |x|)
    (hcontents : ∀ k, 0 ≤ (d.block k).content)
    (hfirst : (d.block ⟨0,hchain.1⟩).content ≤ 1)
    (interior : ∀ t ε i j,
      ℓ < (d.block t).content → (d.block t).content < h →
      d.topBlock i = t → d.bottomBlock j = t → d.lowestWeight.DirectionalStrict ε i j →
        F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ))
    (exterior : ∀ a z ε i j, d.Reaches a h → a ≤ z →
      d.IsSemisphericalOn a z ε → d.IsChainDirection a z ε i j →
      d.lowestWeight.DirectionalStrict ε i j →
        F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ)) :
    ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  obtain ⟨c,hzero,hvalues,hcover,hstep⟩ := UnitaryBlockDatum.attach_origin hchain hfirst
  have hav : d.AvoidsGap ℓ h := by
    refine ⟨hgap,fun x hx ↦ ?_⟩
    rcases le_total x 0 with hn|hp
    · exact Or.inl (hn.trans hℓ)
    · simpa only [abs_of_nonneg hp] using ha x hx
  apply M.zero_chain_absolute_spectrum_bound h32 hM d H hd hchain hH hpos
    hℓ hav hcontents c hzero hvalues hcover hstep
  · intro t ε i j htℓ hth hi hj hstrict
    exact no_directional_witness_of_theorem23 F I h23 b d H HX hHX hb hpos hXpos ε i j
      (interior t ε i j htℓ hth hi hj hstrict)
  · intro a z ε i j ha₀ haz hs hd' ht
    exact no_directional_witness_of_theorem23 F I h23 b d H HX hHX hb hpos hXpos ε i j
      (exterior a z ε i j ha₀ haz hs hd' ht)

end UnitarySignatureContext
end ClassicalFPP.ABPTV
