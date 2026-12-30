import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CoordinateEquivCoaction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! Composition of two changes of coordinates of Harish-Chandra pairs. -/

noncomputable section
open CategoryTheory TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
-- Transport by the identity preserves the entire coaction.  Keeping this
-- equality at the level of comodules avoids comparing tensor components.
private theorem centralCut_compose_coactions {A B C U : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup U] [Module ℂ U]
    (φ : A ≃ₐc[ℂ] B) (ψ : B ≃ₐc[ℂ] C) (s : TauCeti.Comodule ℂ A U) :
    let src := corestrictRationalComodule ψ.toBialgHom.toCoalgHom
      (corestrictRationalComodule φ.toBialgHom.toCoalgHom s)
    let tgt := corestrictRationalComodule (φ.trans ψ).toBialgHom.toCoalgHom s
    src = RationalComodule.transport tgt (LinearEquiv.refl ℂ U) := by
  intro src tgt
  have h : src = tgt := corestrictRationalComodule_comp φ.toBialgHom ψ.toBialgHom s
  rw [h]
  apply TauCeti.Comodule.ext
  change tgt.coact = (TensorProduct.map (LinearMap.id : Module.End ℂ U)
    (LinearMap.id : Module.End ℂ C)).comp (tgt.coact.comp LinearMap.id)
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

private def centralCut_pairIso_of_transport {C h : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing h] [LieAlgebra ℂ h] (K : GKCoordinates C h) [K.Presentation] (X Z : Representations.{0} K)
    (f : X.V ≃ₗ[ℂ] Z.V) (ha : ∀ x v, f (X.action x v) = Z.action x (f v))
    (he : X.coaction = RationalComodule.transport Z.coaction f) : X ≅ Z := by
  refine Representations.isoOfLinearEquiv f ⟨ha, ?_⟩
  change Z.coaction.coact.comp f.toLinearMap =
    (f.toLinearMap.rTensor C).comp X.coaction.coact
  rw [he]
  letI := Z.coaction
  letI := RationalComodule.transport Z.coaction f
  exact (RationalComodule.transportHom Z.coaction f).map_coact.symm

/-- Transport along two consecutive pair isomorphisms agrees with transport
along their composite, by the identity on the underlying vector space. -/
def pairCoordinateCompositionIso {A B C g h l : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates A g) (Q : GKCoordinates B h) (R : GKCoordinates C l)
    [P.Presentation] [Q.Presentation] [R.Presentation]
    (hB : AlgebraicPointsSeparate B) (hC : AlgebraicPointsSeparate C)
    (φ : A ≃ₐc[ℂ] B) (ψ : B ≃ₐc[ℂ] C) (j : h ≃ₗ⁅ℂ⁆ g) (k : l ≃ₗ⁅ℂ⁆ h)
    (hi : ∀ t, j (Q.inclusion t) = P.inclusion (coordinateTangentMap φ.toBialgHom t))
    (ha : ∀ (p : B →ₐ[ℂ] ℂ) (x : h),
      j (atPoint p Q.adjoint x) = atPoint (p.comp φ.toAlgEquiv.toAlgHom) P.adjoint (j x))
    (hi' : ∀ t, k (R.inclusion t) = Q.inclusion (coordinateTangentMap ψ.toBialgHom t))
    (ha' : ∀ (p : C →ₐ[ℂ] ℂ) (x : l),
      k (atPoint p R.adjoint x) = atPoint (p.comp ψ.toAlgEquiv.toAlgHom) Q.adjoint (k x))
    (hi'' : ∀ t, (k.trans j) (R.inclusion t) =
      P.inclusion (coordinateTangentMap (φ.trans ψ).toBialgHom t))
    (ha'' : ∀ (p : C →ₐ[ℂ] ℂ) (x : l),
      (k.trans j) (atPoint p R.adjoint x) =
        atPoint (p.comp (φ.trans ψ).toAlgEquiv.toAlgHom) P.adjoint ((k.trans j) x))
    (U : Representations.{0} P) :
    (pairCoordinateEquivalenceOfIso Q R hC ψ k hi' ha').functor.obj
      ((pairCoordinateEquivalenceOfIso P Q hB φ j hi ha).functor.obj U) ≅
    (pairCoordinateEquivalenceOfIso P R hC (φ.trans ψ) (k.trans j) hi'' ha'').functor.obj U := by
  refine centralCut_pairIso_of_transport R _ _ (LinearEquiv.refl ℂ U.V) (fun _ _ ↦ rfl) ?_
  simp only [pairCoordinateEquivalenceOfIso_coaction]
  exact centralCut_compose_coactions φ ψ U.coaction

end ClassicalFPP.SectionFour
