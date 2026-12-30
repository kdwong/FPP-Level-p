import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayerApplications
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionFourCharacterTwistTypes
import AlgebraicFPP.CompactTypeIndex
import ClassicalFPP.CompactTypeExistence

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
/-- Equation (4) of Theorem 3.12. Tensoring with a common vector in the
remaining factors preserves the opposition of signs, irrespective of
the normalization of the form on the full Levi. -/
theorem first_level_of_residual_index
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (Jres : HC.{0} R.pair) (hs : Simple Jres)
    (μ τ : CompactType A₀) (hμ : μ.Occurs (inCoordinates R Jres).coaction)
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
    (σu : CompactType Au) (hσu : σu.Occurs (inCoordinates Ru Ju).coaction)
    (μprod τprod : CompactType (A₀ ⊗[ℝ] Au))
    (hμprod : SectionFour.IsRationalProductCompactType μ σu μprod)
    (hτprod : SectionFour.IsRationalProductCompactType τ σu τprod)
    (lowestProduct : letI : TauCeti.Comodule ℂ B₁ (Fin (I.selectedLevi h23).lowestType.dim → ℂ) :=
        (I.selectedLevi h23).lowestType.action
      letI : TauCeti.Comodule ℂ B₁ (Fin μprod.dim → ℂ) :=
        (productLeviCompactType PZ.coordinates μprod).action
      TauCeti.Comodule.Hom ℂ B₁ (Fin (I.selectedLevi h23).lowestType.dim → ℂ) (Fin μprod.dim → ℂ))
    (hlowestProduct : letI : TauCeti.Comodule ℂ B₁ (Fin (I.selectedLevi h23).lowestType.dim → ℂ) :=
        (I.selectedLevi h23).lowestType.action
      letI : TauCeti.Comodule ℂ B₁ (Fin μprod.dim → ℂ) :=
        (productLeviCompactType PZ.coordinates μprod).action
      Function.Surjective lowestProduct)
    (τX : CompactType AX) (shift : C₁.Weight)
    (hTweight : C₁.IsLeviHighestWeight (productLeviCompactType PZ.coordinates τprod)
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
  letI := μ.isotypic_nontrivial_of_occurs _ hμ
  obtain ⟨x,hx⟩ := exists_ne (0 : μ.isotypic (inCoordinates R Jres).coaction)
  have hp := hpos x x.property (fun h ↦ hx (Subtype.ext h))
  obtain ⟨v,hvτ,hv⟩ := (SectionNine.compact_type_negative_index
    (J := Jres) (R := R) K hreal H τ).mp hq
  have hh₀ : H.toForm ≠ 0 := by
    intro hz
    apply ne_of_lt hv
    rw [hz]
    rfl
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨HX,hHX⟩
  have hbnz : b.toForm ≠ 0 := by
    intro hz
    letI := (I.selectedLevi h23).irreducible.1
    obtain ⟨z, hz₀⟩ := exists_ne (0 : (I.selectedLevi h23).inducing.V)
    exact hz₀ (hb.1 z (fun y ↦ by rw [hz]; rfl))
  obtain ⟨w,_,c,hc,hform,htype⟩ := PZ.spectator_slice b hbnz
    ((inCoordinates_simple R Jres).mp hs)
    (Representations.admissible (inCoordinates R Jres) (inCoordinates_hc R Jres))
    ((inCoordinates_simple Ru Ju).mp hsu)
    K.complexPoints K.separating K.regular hres
    Ku.complexPoints Ku.separating Ku.regular hus H hh₀ σu hσu
  let T := productLeviCompactType PZ.coordinates τprod
  let xZ : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction :=
    ⟨PZ.tensorMap (x.val ⊗ₜ[ℂ] w), leviCompactType_isotypic_le_of_type_surjection
      (I.selectedLevi h23).lowestType (productLeviCompactType PZ.coordinates μprod)
      (I.selectedLevi h23).inducing lowestProduct hlowestProduct (htype μ μprod hμprod _ x.property)⟩
  let vZ : T.isotypic (I.selectedLevi h23).inducing.coaction :=
    ⟨PZ.tensorMap (v ⊗ₜ[ℂ] w), htype τ τprod hτprod _ hvτ⟩
  have hdiag (y : Jres.obj.V) :
      (b.toForm (PZ.tensorMap (y ⊗ₜ[ℂ] w)) (PZ.tensorMap (y ⊗ₜ[ℂ] w))).re =
        c * (H.toForm y y).re := by
    rw [hform]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hvZ : (vZ : (I.selectedLevi h23).inducing.V) ≠ 0 := by
    intro hz
    have hd := hdiag v
    change (b.toForm vZ vZ).re = c * (H.toForm v v).re at hd
    simp only [hz, map_zero, Complex.zero_re] at hd
    exact (mul_ne_zero hc (ne_of_lt hv)) hd.symm
  have hT := SectionFour.leviType_occurs_of_mem_isotypic T
    (I.selectedLevi h23).inducing.coaction vZ.property hvZ
  refine I.first_level_indefinite h23 HX hHX b hb T τX shift hT
    hTweight hdom hτweight hτX xZ vZ ?_
  change (b.toForm (PZ.tensorMap (x.val ⊗ₜ[ℂ] w)) _).re *
    (b.toForm (PZ.tensorMap (v ⊗ₜ[ℂ] w)) _).re < 0
  rw [hdiag, hdiag, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) (mul_neg_of_pos_of_neg hp hv)

end ClassicalFPP.SectionThree
