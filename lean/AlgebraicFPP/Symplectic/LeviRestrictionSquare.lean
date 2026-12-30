import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.TensorColinearFactor
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! Compatibility of tangent inclusions and adjoint actions under a change of Levi coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 455000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.QuaternionicRay
attribute [local instance 100] LieRing.ofAssociativeRing

theorem corestrict_comp {B C D V : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D)
    (χ : B →ₐc[ℂ] D) (he : ψ.comp φ = χ) (c : TauCeti.Comodule ℂ B V) :
    corestrictRationalComodule ψ.toCoalgHom (corestrictRationalComodule φ.toCoalgHom c) =
      corestrictRationalComodule χ.toCoalgHom c :=
  (corestrictRationalComodule_comp φ ψ c).trans
    (congrArg (fun k : B →ₐc[ℂ] D ↦ corestrictRationalComodule k.toCoalgHom c) he)

theorem tangent_comp {B C D : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    (φ : B →ₐc[ℂ] C) (ψ : C →ₐc[ℂ] D) (χ : B →ₐc[ℂ] D)
    (he : ψ.comp φ = χ) (z : AlgebraicGroupLieAlgebra ℂ D) :
    coordinateTangentMap φ (coordinateTangentMap ψ z) = coordinateTangentMap χ z :=
  DFunLike.congr_fun ((coordinateTangentMap_comp φ ψ).symm.trans
    (congrArg (fun k : B →ₐc[ℂ] D ↦ coordinateTangentMap k) he)) z

theorem restrict_adjoint {B C V W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (φ : B →ₐc[ℂ] C)
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (j : V →ₗ[ℂ] W) (hj : (j.rTensor B).comp c.coact = d.coact.comp j) :
    (j.rTensor C).comp (corestrictRationalComodule φ.toCoalgHom c).coact =
      (corestrictRationalComodule φ.toCoalgHom d).coact.comp j := by
  letI := c
  letI := d
  let F : TauCeti.Comodule.Hom ℂ B V W := ⟨j, hj⟩
  letI := corestrictRationalComodule φ.toCoalgHom c
  letI := corestrictRationalComodule φ.toCoalgHom d
  exact (TauCeti.Comodule.corestrictHom φ.toCoalgHom F).map_coact

theorem restrict_to_levi
    {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g)
    {L M : LieSubalgebra ℂ g} (Q : GKCoordinates B L) (Q' : GKCoordinates C M)
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (φ : B →ₐc[ℂ] C) (hφ : φ.comp r = r')
    (j : M →ₗ⁅ℂ⁆ L) (hj : ∀ x : M, (j x).val = x.val)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : M.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (ha : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (ha' : (M.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp M.incl.toLinearMap) :
    j.comp Q'.inclusion = (coordinateRestrictedPair Q φ).inclusion ∧
      (j.toLinearMap.rTensor C).comp Q'.adjoint.coact =
        (coordinateRestrictedPair Q φ).adjoint.coact.comp j.toLinearMap := by
  constructor
  · apply LieHom.ext
    intro D
    apply Subtype.val_injective
    exact (hj (Q'.inclusion D)).trans ((LieHom.congr_fun hQ' D).trans
      ((congrArg P.inclusion (tangent_comp r φ r' hφ D).symm).trans
        (LieHom.congr_fun hQ (coordinateTangentMap φ D)).symm))
  letI : Module.Flat ℂ C :=
    @Module.Flat.of_free ℂ C _ _ _ (Module.Free.of_divisionRing ℂ C)
  have h := restrict_adjoint φ Q.adjoint (corestrictRationalComodule r.toCoalgHom P.adjoint)
    L.incl.toLinearMap ha
  rw [corestrict_comp r φ r' hφ] at h
  exact rTensor_colinear_of_injective_factor
    L.incl.toLinearMap Subtype.val_injective j.toLinearMap M.incl.toLinearMap
    Q'.adjoint.coact (coordinateRestrictedPair Q φ).adjoint.coact
    (coordinateRestrictedPair P r').adjoint.coact (LinearMap.ext hj) h ha'


end ClassicalFPP.SectionFive.QuaternionicRay
