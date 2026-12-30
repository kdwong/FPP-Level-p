import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.ProductCoordinateTangent

/-! The coefficient of two associated parabolics with the same embedded Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates A g) {x y : LieSubalgebra ℂ g}
  (L : GKCoordinates B x) [L.Presentation] (M : GKCoordinates C y) [M.Presentation]
  (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)

/-- If both Levi pairs have the same Lie inclusion and compact subgroup
in the ambient pair, an inducing module on one pair defines a module on
the other pair, with the indicated intertwining equations. -/
theorem common_levi_coefficient
    (j : y →ₗ⁅ℂ⁆ x) (hj : ∀ X, (j X).val = X.val)
    (hL : x.incl.comp L.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hM : y.incl.comp M.inclusion = (coordinateRestrictedPair P s).inclusion)
    (ha : (x.incl.toLinearMap.rTensor B).comp L.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp x.incl.toLinearMap)
    (hb : (y.incl.toLinearMap.rTensor C).comp M.adjoint.coact =
      (coordinateRestrictedPair P s).adjoint.coact.comp y.incl.toLinearMap)
    (heq : ∃ e : B ≃ₐc[ℂ] C, (e : B →ₐc[ℂ] C).comp r = s)
    (hB : AlgebraicPointsSeparate B) (Z : Representations.{0} L) :
    ∃ (e : B ≃ₐc[ℂ] C) (Z' : Representations.{0} M),
      let q : B →ₐc[ℂ] C := e
      ∃ F : Z.V ≃ₗ[ℂ] Z'.V,
        q.comp r = s ∧ (∀ X v, F (Z.action (j X) v) = Z'.action X (F v)) ∧
          Z'.coact.comp F.toLinearMap =
            (TensorProduct.map F.toLinearMap q.toAlgHom.toLinearMap).comp Z.coact := by
  obtain ⟨e,he⟩ := heq
  let q : B →ₐc[ℂ] C := e
  let q' : C →ₐc[ℂ] B := e.symm
  have hC : AlgebraicPointsSeparate C := by
    intro a b h
    apply e.symm.injective
    apply hB
    exact fun k ↦ h (k.comp q'.toAlgHom)
  have hincl (D : AlgebraicGroupLieAlgebra ℂ C) :
      j (M.inclusion D) = L.inclusion (coordinateTangentMap q D) := by
    apply Subtype.ext
    rw [hj]
    have hD : coordinateTangentMap s D = coordinateTangentMap r (coordinateTangentMap q D) :=
      (congrArg (fun f : A →ₐc[ℂ] C ↦ coordinateTangentMap f D) he).symm.trans
        (LieHom.congr_fun (coordinateTangentMap_comp r q) D)
    exact (LieHom.congr_fun hM D).trans ((congrArg P.inclusion hD).trans
      (LieHom.congr_fun hL (coordinateTangentMap q D)).symm)
  have hadj (k : C →ₐ[ℂ] ℂ) (X : y) :
      j (atPoint k M.adjoint X) = atPoint (k.comp q.toAlgHom) L.adjoint (j X) := by
    apply Subtype.ext
    rw [hj]
    have hk : (k.comp q.toAlgHom).comp r.toAlgHom = k.comp s.toAlgHom := by
      rw [AlgHom.comp_assoc, show q.toAlgHom.comp r.toAlgHom = s.toAlgHom
        from congrArg BialgHom.toAlgHom he]
    have hx := atPoint_natural (k.comp q.toAlgHom)
      (c := L.adjoint) (d := (coordinateRestrictedPair P r).adjoint) x.incl.toLinearMap ha (j X)
    have hy := atPoint_natural k
      (c := M.adjoint) (d := (coordinateRestrictedPair P s).adjoint) y.incl.toLinearMap hb X
    refine hy.symm.trans ((pairCoordinate_corestrict_atPoint s P.adjoint k X.val).trans ?_)
    refine Eq.trans ?_ ((pairCoordinate_corestrict_atPoint r P.adjoint
      (k.comp q.toAlgHom) (j X).val).symm.trans hx)
    rw [hk,hj]
  refine ⟨e,pairCoordinateTransport L M q j hincl hadj hC Z,
    LinearEquiv.refl ℂ Z.V,he,fun _ _ ↦ rfl,?_⟩
  change (pairCoordinateTransport L M q j hincl hadj hC Z).coaction.coact.comp LinearMap.id =
    (TensorProduct.map LinearMap.id q.toAlgHom.toLinearMap).comp Z.coact
  rw [LinearMap.comp_id]
  exact congrArg (fun c : TauCeti.Comodule ℂ C Z.V ↦ c.coact)
    (pairCoordinateTransport_coaction L M q j hincl hadj hC Z)

end ClassicalFPP.SectionFour
