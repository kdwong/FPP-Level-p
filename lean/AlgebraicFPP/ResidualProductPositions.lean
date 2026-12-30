import SharedGK.Modules.Basic
import ClassicalFPP.LeviProductPositions
import AlgebraicFPP.DeformationTransfer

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

include K in
set_option maxHeartbeats 1600000 in

/-- Equation (4) using just the two highest weights on the product Levi.
The occurrence on the unchanged factor and the identification of the
lowest compact type follow from the highest weight on the product. -/
theorem first_level_of_product_weights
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
    (σu : CompactType Au) (τX : CompactType AX) (shift : C₁.Weight)
    (hbase : ∀ U, SectionFour.IsRationalProductCompactType μ σu U →
       C₁.IsLeviHighestWeight (productLeviCompactType PZ.coordinates U)
         (I.selectedLevi h23).lowestWeight)
    (htarget : ∀ U, SectionFour.IsRationalProductCompactType τ σu U →
       C₁.IsLeviHighestWeight (productLeviCompactType PZ.coordinates U)
         ((I.selectedLevi h23).lowestWeight + shift))
    (hdom : C₁.compactDominant (I.weight + shift))
    (hτweight : DX.IsHighestWeight τX (I.weight + shift)) (hτX : DX.IsNeighbor I.lowestType τX) :
    IndefiniteOn HX.toForm (ABPTV.firstLevel (P := PX) RX DX X) := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  letI : MeasurableSpace Ku.K := borel Ku.K
  letI : BorelSpace Ku.K := ⟨rfl⟩
  have hres (k : K.K) : γ.coordinate.point (K.complexPoints k) = K.complexPoints k := by
    rw [hreal]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hus (k : Ku.K) : γu.coordinate.point (Ku.complexPoints k) = Ku.complexPoints k := by
    rw [hu]
    exact complexificationConjugation_fixed_realPoint (Ku.point k).ofConv
  have pr : SectionFive.CompactRealization γ :=
    .mk K.complexPoints K.separating K.regular hres
  have pu : SectionFive.CompactRealization γu :=
    .mk Ku.complexPoints Ku.separating Ku.regular hus
  obtain ⟨hμ,hposn⟩ := SectionFive.product_positions (h23 := h23) I rfl rfl PZ pr pu
    ((inCoordinates_simple Ru Ju).mp hsu) μ σu hbase
  refine (hposn τ shift htarget).indefinite HX hHX I.lowest ((inCoordinates_simple R Jres).mp hs)
    (Representations.admissible (inCoordinates R Jres) (inCoordinates_hc R Jres)) pr ?_
    (fun _ ↦ hdom) ⟨τX,hτweight,hτX⟩
  letI := μ.isotypic_nontrivial_of_occurs _ hμ
  obtain ⟨x,hx⟩ := exists_ne (0 : μ.isotypic (inCoordinates R Jres).coaction)
  have hp := hpos x x.property (fun h ↦ hx (Subtype.ext h))
  obtain ⟨v,hvτ,hv⟩ := (SectionNine.compact_type_negative_index
    (J := Jres) (R := R) K hreal H τ).mp hq
  exact ⟨H,x,⟨v,hvτ⟩,mul_neg_of_pos_of_neg hp hv⟩

end ClassicalFPP.SectionThree
