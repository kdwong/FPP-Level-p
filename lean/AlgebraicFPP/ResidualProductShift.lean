import SharedGK.Modules.Basic
import AlgebraicFPP.LeviFactorWeights
import AlgebraicFPP.ResidualProductPositions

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
set_option maxHeartbeats 1200000 in
/-- The two weights on the residual compact factor are ξ and η.
Their difference, extended by zero, gives exactly the change of
highest weight in (4), regardless of the weight of the other factor. -/
theorem first_level_of_residual_shift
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
    (σu : CompactType Au) (τX : CompactType AX) (ξ η ξu : C₁.Weight)
    (hμ : HighestAlong C₁ (CompactFactors.first PZ.coordinates) μ ξ)
    (hτ : HighestAlong C₁ (CompactFactors.first PZ.coordinates) τ η)
    (hσ : HighestAlong C₁ (CompactFactors.second PZ.coordinates) σu ξu)
    (hlo : (I.selectedLevi h23).lowestWeight = ξ + ξu)
    (hdom : C₁.compactDominant (I.weight + (η - ξ)))
    (hτweight : DX.IsHighestWeight τX (I.weight + (η - ξ))) (hτX : DX.IsNeighbor I.lowestType τX) :
    IndefiniteOn HX.toForm (ABPTV.firstLevel (P := PX) RX DX X) := by
  refine first_level_of_product_weights K hreal Jres hs μ τ H hpos hq I h23 HX hHX
    Ku hu Ju hsu PZ σu τX (η - ξ) ?_ ?_ hdom hτweight hτX
  · rw [hlo]
    exact highest_of_factors C₁ PZ.coordinates hμ hσ
  · have he : (I.selectedLevi h23).lowestWeight + (η - ξ) = η + ξu := by
      rw [hlo]
      abel
    rw [he]
    exact highest_of_factors C₁ PZ.coordinates hτ hσ

end ClassicalFPP.SectionThree
