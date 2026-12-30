import AlgebraicFPP.Symplectic.TranslatedPresentation
import ClassicalFPP.UnitaryBlockInduction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! The Lie inclusions and compact restrictions of a unitary block under a change of coordinates. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open RationalComodule ABPTV

variable {A B D g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} {T : GKCoordinates B g} {W : GKCoordinates B l}
  {r : A →ₐc[ℂ] B} {j : l →ₗ⁅ℂ⁆ g}

theorem PairLieInclusion.translate (h : PairLieInclusion W T j) (a : B ≃ₐc[ℂ] D) :
    PairLieInclusion (translatedPair W a) (translatedPair T a) j :=
  ⟨LieHom.ext fun X ↦ DFunLike.congr_fun h.1 (coordinateTangentMap a.toBialgHom X),
    corestrict_linear a W.adjoint T.adjoint j.toLinearMap h.2⟩

theorem PairCompactRestriction.translate_target (h : PairCompactRestriction P T r)
    (a : B ≃ₐc[ℂ] D) :
    PairCompactRestriction P (translatedPair T a) (a.toBialgHom.comp r) := by
  obtain ⟨⟨i,hi,he⟩,hc⟩ := h
  refine ⟨⟨i.comp (coordinateTangentMap a.toBialgHom),?_,?_⟩,?_⟩
  · intro X
    rw [LieHom.comp_apply,hi,coordinateTangentMap_functional] <;> rfl
  · change _ = T.inclusion.comp (coordinateTangentMap a.toBialgHom)
    rw [← he] <;> rfl
  · change T.adjoint = corestrictRationalComodule r.toCoalgHom P.adjoint at hc
    change corestrictRationalComodule a.toBialgHom.toCoalgHom T.adjoint = _
    rw [hc]
    exact corestrictRationalComodule_comp r a.toBialgHom P.adjoint

theorem PairCompactRestriction.translate_source (h : PairCompactRestriction P T r)
    (a : A ≃ₐc[ℂ] D) :
    PairCompactRestriction (translatedPair P a) T (r.comp a.symm.toBialgHom) := by
  obtain ⟨⟨i,hi,he⟩,hc⟩ := h
  refine ⟨⟨(coordinateTangentMap a.symm.toBialgHom).comp i,?_,?_⟩,?_⟩
  · intro X
    rw [LieHom.comp_apply,coordinateTangentMap_functional,hi] <;> rfl
  · apply LieHom.ext
    intro X
    change P.inclusion (coordinateTangentMap a.toBialgHom
      (coordinateTangentMap a.symm.toBialgHom (i X))) = T.inclusion X
    exact (congrArg P.inclusion (tangent_inverse a.symm (i X))).trans
      (DFunLike.congr_fun he X)
  · change T.adjoint = corestrictRationalComodule r.toCoalgHom P.adjoint at hc
    change T.adjoint = corestrictRationalComodule (r.comp a.symm.toBialgHom).toCoalgHom
      (corestrictRationalComodule a.toBialgHom.toCoalgHom P.adjoint)
    have h : (r.comp a.symm.toBialgHom).comp a.toBialgHom = r :=
      DFunLike.ext _ _ fun x ↦ congrArg r (a.symm_apply_apply x)
    rw [corestrictRationalComodule_comp,h,hc]

end UnitaryMatrixCoordinates

end ClassicalFPP
