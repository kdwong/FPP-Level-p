import SharedGK.Modules.Basic
import AlgebraicFPP.ChainSpectrum
import AlgebraicFPP.HCTerminalTransfer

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

/-- Lemma 3.3(a). If both directions transfer from a chain of positive
content, its signed spectrum lies in a single permitted component.
The lower unbounded component is excluded by positivity of the means. -/
theorem lemma33a
    (M : UnitaryMatrixCoordinates F) (hM : M.IsStandard)
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P')
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (restriction : ∀ ε i j, F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ))
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (ha : ∀ x ∈ d.spectrum, |x| ≤ ℓ ∨ h ≤ |x|)
    (hcontents : ∀ k, 0 < (d.block k).content) :
    (∀ x ∈ d.spectrum, h ≤ x) ∨ ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  have hp := d.exists_positive_spectral_coordinate hd hchain.1 hcontents
  obtain ⟨n,s,hs,he⟩ := d.ordered_signed_spectrum (by
    obtain ⟨x,hx,_⟩ := hp
    exact ⟨x,hx⟩)
  refine M.signed_spectral_separation h31 hM d H hd hchain hH hpos
    (fun ε i j ↦ no_directional_witness_of_theorem23 F I h23 b d H HX hHX hb hpos hXpos
      ε i j (restriction ε i j)) s hs.monotone he hℓ hgap ?_ hp
  intro x hx
  rcases ha x hx with hl|hh
  · exact Or.inr (Or.inl (abs_le.mp hl))
  · rcases le_total 0 x with hx'|hx'
    · exact Or.inr (Or.inr (by simpa [abs_of_nonneg hx'] using hh))
    · rw [abs_of_nonpos hx'] at hh
      exact Or.inl (by linarith)

end UnitarySignatureContext
end ClassicalFPP.ABPTV
