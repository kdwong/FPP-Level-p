import SharedGK.Modules.Basic
import AlgebraicFPP.ProductTypeMultiplicity
import AlgebraicFPP.ResidualProductShift

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)


open CompactFactors

include K in
/-- Equation (4) for the lowest type corresponding to the given residual type.
The compact contribution from the remaining factors is recovered by restriction. -/
theorem first_level_of_selected_occurrence
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (Jres : HC.{0} R.pair) (hs : Simple Jres)
    (μ τ : CompactType A₀)
    (H : (inCoordinates (P := P) R Jres).InvariantHermitianForm γ)
    (hpos : ∀ x : Jres.obj.V, x ∈ μ.isotypic (inCoordinates R Jres).coaction →
      x ≠ 0 → 0 < (H.toForm x x).re)
    (hq : SectionNine.NegativeIndexAtLeast H.toForm Jres.obj.compactAction (R.action τ.action) 1)
    {AX gX B₁ : Type} [CommRing AX] [HopfAlgebra ℝ AX] [LieRing gX] [LieAlgebra ℝ gX]
    [FiniteDimensional ℝ gX] [LieAlgebra.IsSemisimple ℝ gX]
    [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] gX)] [CommRing B₁] [HopfAlgebra ℂ B₁]
    {PX : CartanPair AX gX} [RX : PX.pairCoordinates.Presentation] {X : HC.{0} RX.pair}
    {DX : CompactWeightData PX} {Q : ProperThetaStableParabolic PX B₁} [Q.ambientPair.Presentation]
    {C₁ : BottomLayerCartan DX Q} (I : ABPTV.BottomLayerInput C₁ X)
    (h23 : ABPTV.Theorem23Statement PX)
    (HX : ABPTV.InvariantHermitianForm (P := PX) RX X) (hHX : HX.Nondegenerate)
    {Au gu : Type} [CommRing Au] [HopfAlgebra ℝ Au] [LieRing gu] [LieAlgebra ℂ gu]
    {Pu : GKCoordinates (ℂ ⊗[ℝ] Au) gu} [Ru : Pu.Presentation] {γu : PairConjugation Pu}
    (Ku : CompactRealization Au) (hu : γu.coordinate = CoordinateConjugation.complexification Au)
    (Ju : HC.{0} Ru.pair) (hsu : Simple Ju)
    (PZ : LeviProductPresentation (Q.leviPairConjugation C₁.realAdjoint) γ γu
      (I.selectedLevi h23).inducing (inCoordinates R Jres) (inCoordinates Ru Ju))
    (hmatch : (on_product PZ.coordinates (I.selectedLevi h23).lowestType).Occurs
      (productRationalTensor μ.action (inCoordinates Ru Ju).coaction))
    (τX : CompactType AX)
    (hdom : C₁.compactDominant (I.weight + residualChange C₁ PZ.coordinates μ τ))
    (hτweight : DX.IsHighestWeight τX (I.weight + residualChange C₁ PZ.coordinates μ τ))
    (hτX : DX.IsNeighbor I.lowestType τX) :
    IndefiniteOn HX.toForm (ABPTV.firstLevel (P := PX) RX DX X) := by
  obtain ⟨σu,ζ,hζ,he⟩ := complementary_weight C₁ PZ.coordinates K Ku
    (inCoordinates Ru Ju).coaction (I.selectedLevi h23).lowest.2.1 hmatch
  exact first_level_of_residual_shift K hreal Jres hs μ τ H hpos hq I h23 HX hHX
    Ku hu Ju hsu PZ σu τX (extendedWeight C₁ PZ.coordinates μ)
    (extendedWeight C₁ PZ.coordinates τ) ζ
    (extendedWeight_highest C₁ PZ.coordinates μ) (extendedWeight_highest C₁ PZ.coordinates τ)
    hζ he hdom hτweight hτX

end ClassicalFPP.SectionThree
