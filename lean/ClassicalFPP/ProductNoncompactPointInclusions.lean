import ClassicalFPP.ProductNoncompactInclusions
import ClassicalFPP.ProductCompactPoints

noncomputable section

open Representation WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

private theorem atPoint_corestrict {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U)
    (f : B →ₐc[ℂ] C) (p : C →ₐ[ℂ] ℂ) (u : U) :
    atPoint p (letI := c; Corestrict (M := U) f.toCoalgHom) u =
      atPoint (p.comp f.toAlgHom) c u := by
  let _ := c
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact u)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

private def pointIntertwinerOfCorestrictedHom {B C K L U V : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [Group K] [Group L] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f : B →ₐc[ℂ] C) (π : K →* L)
    (ε₁ : L →* WithConv (B →ₐ[ℂ] ℂ)) (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (he : ∀ k, (ε k).ofConv.comp f.toAlgHom = (ε₁ (π k)).ofConv)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ C V)
    (F : letI := c; letI := Corestrict (M := U) f.toCoalgHom; letI := d
      Hom ℂ C U V) :
    IntertwiningMap (((pointRepresentation c).comp ε₁).comp π)
      ((pointRepresentation d).comp ε) := by
  let _ := c
  let _ := Corestrict (M := U) f.toCoalgHom
  let _ := d
  refine ⟨F.toLinearMap, ?_⟩
  intro k
  apply LinearMap.ext
  intro u
  have hp := atPoint_corestrict (B := B) (C := C) c f (ε k).ofConv u
  rw [he] at hp
  have hn := atPoint_natural (B := C) (ε k).ofConv F.toLinearMap F.map_coact u
  exact (congrArg F hp).symm.trans hn.symm

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  {G H : Type*} [Group G] [Group H]
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The first noncompact factor embeds equivariantly for the actual compact
point action of the original product. -/
def productNoncompactLeftIntertwiner :
    letI := P.adjoint; letI := (productCartanPair P Q).adjoint
    IntertwiningMap
      (((pointRepresentation (B := ℂ ⊗[ℝ] A₁) D₁.noncompact.instComodule).comp ε₁).comp
        (MonoidHom.fst G H))
      ((pointRepresentation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productNoncompactSubcomodule D₁ D₂).instComodule).comp
        (productPointHom A₁ A₂ ε₁ ε₂)) := by
  let _ := P.adjoint
  let _ := (productCartanPair P Q).adjoint
  have F := pointIntertwinerOfCorestrictedHom (B := ℂ ⊗[ℝ] A₁)
    (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (K := G × H) (L := G)
    (U := D₁.noncompact) (V := productNoncompactSubcomodule D₁ D₂)
  have F := F (productCoordinateInl A₁ A₂) (MonoidHom.fst G H)
  have F := F ε₁ (productPointHom A₁ A₂ ε₁ ε₂)
  have F := F (fun k => productPointHom_comp_inl A₁ A₂ ε₁ ε₂ k.1 k.2)
  have F := F D₁.noncompact.instComodule (productNoncompactSubcomodule D₁ D₂).instComodule
  exact F (productNoncompactInl D₁ D₂)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The second noncompact factor embeds equivariantly for the actual compact
point action of the original product. -/
def productNoncompactRightIntertwiner :
    letI := Q.adjoint; letI := (productCartanPair P Q).adjoint
    IntertwiningMap
      (((pointRepresentation (B := ℂ ⊗[ℝ] A₂) D₂.noncompact.instComodule).comp ε₂).comp
        (MonoidHom.snd G H))
      ((pointRepresentation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productNoncompactSubcomodule D₁ D₂).instComodule).comp
        (productPointHom A₁ A₂ ε₁ ε₂)) := by
  let _ := Q.adjoint
  let _ := (productCartanPair P Q).adjoint
  have F := pointIntertwinerOfCorestrictedHom (B := ℂ ⊗[ℝ] A₂)
    (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (K := G × H) (L := H)
    (U := D₂.noncompact) (V := productNoncompactSubcomodule D₁ D₂)
  have F := F (productCoordinateInr A₁ A₂) (MonoidHom.snd G H)
  have F := F ε₂ (productPointHom A₁ A₂ ε₁ ε₂)
  have F := F (fun k => productPointHom_comp_inr A₁ A₂ ε₁ ε₂ k.1 k.2)
  have F := F D₂.noncompact.instComodule (productNoncompactSubcomodule D₁ D₂).instComodule
  exact F (productNoncompactInr D₁ D₂)

theorem productNoncompactLeftIntertwiner_injective :
    Function.Injective (productNoncompactLeftIntertwiner ε₁ ε₂ D₁ D₂) := by
  change Function.Injective (productNoncompactInl D₁ D₂)
  exact productNoncompactInl_injective D₁ D₂

theorem productNoncompactRightIntertwiner_injective :
    Function.Injective (productNoncompactRightIntertwiner ε₁ ε₂ D₁ D₂) := by
  change Function.Injective (productNoncompactInr D₁ D₂)
  exact productNoncompactInr_injective D₁ D₂

end ClassicalFPP
