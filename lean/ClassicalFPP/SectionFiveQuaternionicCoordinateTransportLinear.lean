import ClassicalFPP.SectionFiveQuaternionicCoordinateComparison

/-! Evaluation and direct summands under changes of the compact and Lie coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

variable {A B g h : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates A g) [P.Presentation] (Q : GKCoordinates B h) [Q.Presentation]
  (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A)
  [(coordinateRestrictedPair P φ).Presentation] [(coordinateRestrictedPair Q ψ).Presentation]
  (i : h →ₗ⁅ℂ⁆ g) (j : g →ₗ⁅ℂ⁆ h)
  (hi : i.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
  (ha : (i.toLinearMap.rTensor B).comp Q.adjoint.coact =
    (coordinateRestrictedPair P φ).adjoint.coact.comp i.toLinearMap)
  (hj : j.comp P.inclusion = (coordinateRestrictedPair Q ψ).inclusion)
  (hb : (j.toLinearMap.rTensor A).comp P.adjoint.coact =
    (coordinateRestrictedPair Q ψ).adjoint.coact.comp j.toLinearMap)

local notation "𝒯" => Representations.restrictCompactFunctor (coordinatePairRestriction P φ) ⋙
  Representations.restrictLieFunctor i hi ha
local notation "𝒰" => Representations.restrictCompactFunctor (coordinatePairRestriction Q ψ) ⋙
  Representations.restrictLieFunctor j hj hb

/-- The map on the original vector spaces associated with an isomorphism
after restriction of the two coordinates. -/
def coordinateTransportLinear
    (X : Representations.{0} P) (Y : Representations.{0} Q) (a : (𝒯).obj X ≅ Y) :
    X.V →ₗ[ℂ] Y.V := Representations.linearMap a.hom

open private coordinate_restriction_coaction from ClassicalFPP.SectionFiveQuaternionicCoordinateComparison

/-- Composing a compact intertwiner with the transported isomorphism
gives an intertwiner for the corestricted coaction. -/
theorem coordinateTransportLinear_colinear
    (X : Representations.{0} P) (Y : Representations.{0} Q) (a : (𝒯).obj X ≅ Y)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V) :
    letI := c
    letI := X.coaction
    ∀ f : TauCeti.Comodule.Hom ℂ A V X.V,
      let E := (coordinateTransportLinear P Q φ i hi ha X Y a).comp f.toLinearMap
      (TensorProduct.map E LinearMap.id).comp (corestrictRationalComodule φ.toCoalgHom c).coact =
        Y.coaction.coact.comp E := by
  letI := c
  letI := X.coaction
  intro f
  let f' := TauCeti.Comodule.corestrictHom φ.toCoalgHom f
  letI := corestrictRationalComodule φ.toCoalgHom X.coaction
  letI := Y.coaction
  letI := corestrictRationalComodule φ.toCoalgHom c
  have hg := (Representations.morphism_intertwines a.hom).2.symm
  change (TensorProduct.map (Representations.linearMap a.hom) LinearMap.id).comp
    ((𝒯).obj X).coaction.coact = Y.coaction.coact.comp (Representations.linearMap a.hom) at hg
  rw [coordinate_restriction_coaction P Q φ i hi ha X] at hg
  let g : TauCeti.Comodule.Hom ℂ B X.V Y.V := ⟨Representations.linearMap a.hom,hg⟩
  exact (g.comp f').map_coact

/-- The projection on a summand of the transported direct sum corresponds
to the projection on that same summand before transport. -/
theorem coordinateTransportLinear_projector
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hij : ∀ z, i (j z) = z)
    (X : Representations.{0} P) (Y : Representations.{0} Q) (a : (𝒯).obj X ≅ Y)
    {Z W : Representations.{0} Q} (b : Y ≅ Z) (p : Z ⟶ W) (k : W ⟶ Z) (z : X.V) :
    let r := inverseCoordinateRestrictionIso P Q φ ψ i j hi ha hj hb hψφ hij X
    let t := (r.symm ≪≫ (𝒰).mapIso a) ≪≫ (𝒰).mapIso b
    let F := coordinateTransportLinear P Q φ i hi ha X Y a
    F (Representations.linearMap (t.hom ≫ (𝒰).map p ≫ (𝒰).map k ≫ t.inv) z) =
      Representations.linearMap (b.hom ≫ p ≫ k ≫ b.inv) (F z) := by
  intro r t F
  change Representations.linearMap a.hom
      (Representations.linearMap a.inv (Representations.linearMap (b.hom ≫ p ≫ k ≫ b.inv) (F z))) = _
  exact LinearMap.congr_fun (congrArg Representations.linearMap a.inv_hom_id) _

end ClassicalFPP.SectionFive
