import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairCoordinateTransport

/-! The radical of an intermediate parabolic as a subspace of the
coarse Levi, including the action of the compact subgroup. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing



theorem subalgebra_range_of_intersection {G V : Type} [LieRing G] [LieAlgebra ℂ G]
    [AddCommGroup V] [Module ℂ V] (L N : LieSubalgebra ℂ G) (f : V →ₗ[ℂ] L)
    (hf : LinearMap.range (L.incl.toLinearMap.comp f) = N.toSubmodule ⊓ L.toSubmodule) :
    LinearMap.range f = (N.comap L.incl).toSubmodule := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    have he : (f v).val ∈ LinearMap.range (L.incl.toLinearMap.comp f) := ⟨v,rfl⟩
    rw [hf] at he
    exact he.1
  · intro hx
    have he : x.val ∈ LinearMap.range (L.incl.toLinearMap.comp f) := by
      rw [hf]
      exact ⟨hx,x.property⟩
    obtain ⟨v,hv⟩ := he
    exact ⟨v,Subtype.ext hv⟩

namespace RelativeNormalizedInductionData

variable {A B C g l h r : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [LieRing h] [LieAlgebra ℂ h] [LieRing r] [LieAlgebra ℂ r]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

theorem radical_point_in_coordinates (p : B →ₐ[ℂ] ℂ) (v : N.radical.V)
    (a : A ≃ₐc[ℂ] C) (x : g) (hx : N.radicalEmbedding v = x) :
    let q := (p.comp N.compact.coordinate.toAlgHom).comp a.symm.toAlgEquiv.toAlgHom
    N.radicalEmbedding (atPoint p N.radical.coaction v) =
      atPoint (q.comp a.toAlgEquiv.toAlgHom) P.adjoint x := by
  intro q
  have hq : q.comp a.toAlgEquiv.toAlgHom = p.comp N.compact.coordinate.toAlgHom :=
    AlgHom.ext fun z ↦ congrArg (p.comp N.compact.coordinate.toAlgHom) (a.symm_apply_apply z)
  rw [hq,← hx]
  exact (atPoint_natural p N.radicalEmbedding N.radical_adjoint v).symm.trans
    ((congrArg (LinearMap.tensorComponent p.toLinearMap)
      (LinearMap.congr_fun N.compact.adjoint_eq (N.radicalEmbedding v))).trans
      (pairCoordinate_corestrict_atPoint N.compact.coordinate P.adjoint p (N.radicalEmbedding v)))

end RelativeNormalizedInductionData
end ClassicalFPP.SectionFour
