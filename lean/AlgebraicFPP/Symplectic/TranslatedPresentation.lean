import AlgebraicFPP.PresentationOfEquiv
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The same Harish–Chandra pair in a second coordinate Hopf algebra. -/

noncomputable section
open Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} (a : A ≃ₐc[ℂ] B)

/-- The complex algebraic group and the two actions are unchanged. -/
def GKCoordinates.Presentation.translated (S : P.Presentation) (a : A ≃ₐc[ℂ] B) : (ABPTV.translatedPair P a).Presentation where
  K := S.K
  pair := S.pair
  coord := a.symm.trans S.coord
  tangent Y := coordinateTangentMap a.symm.toBialgHom (S.tangent Y)
  onto := by
    intro D
    obtain ⟨Y,hY⟩ := S.onto (coordinateTangentMap a.toBialgHom D)
    exact ⟨Y,(congrArg (coordinateTangentMap a.symm.toBialgHom) hY).trans
      (ABPTV.tangent_inverse a D)⟩
  differential Y := by
    rw [coordinateTangentMap_functional,← S.differential] <;> rfl
  embedding Y := by
    change P.inclusion (coordinateTangentMap a.toBialgHom
      (coordinateTangentMap a.symm.toBialgHom (S.tangent Y))) = _
    exact (congrArg P.inclusion (ABPTV.tangent_inverse a.symm (S.tangent Y))).trans
      (S.embedding Y)
  adjoint k := by
    let p := (S.point k).comp a.symm.toBialgHom.toAlgHom
    have he : p.comp a.toBialgHom.toAlgHom = S.point k :=
      AlgHom.ext fun x ↦ congrArg (S.point k) (a.symm_apply_apply x)
    apply LinearMap.ext
    intro x
    change atPoint p (ABPTV.translatedPair P a).adjoint x = S.pair.adjoint k x
    have ht : atPoint p (ABPTV.translatedPair P a).adjoint x =
        atPoint (p.comp a.toBialgHom.toAlgHom) P.adjoint x :=
      ABPTV.translated_point P a (toConv p) x
    rw [ht,he]
    exact LinearMap.congr_fun (S.adjoint k) x

theorem corestrict_linear {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W)
    (i : V →ₗ[ℂ] W) (hi : (i.rTensor A).comp c.coact = d.coact.comp i) :
    (i.rTensor B).comp (corestrictRationalComodule a.toBialgHom.toCoalgHom c).coact =
      (corestrictRationalComodule a.toBialgHom.toCoalgHom d).coact.comp i := by
  letI := c
  letI := d
  letI := corestrictRationalComodule a.toBialgHom.toCoalgHom c
  letI := corestrictRationalComodule a.toBialgHom.toCoalgHom d
  let f : Hom ℂ A V W := ⟨i,hi⟩
  exact (corestrictHom a.toBialgHom.toCoalgHom f).map_coact

end ClassicalFPP
