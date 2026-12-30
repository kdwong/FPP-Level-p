import ClassicalFPP.SectionTenPairIdentification
import AlgebraicFPP.Symplectic.RealizedCoordinates

/-! Isomorphisms of modules under a change of coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

omit [P.Presentation] [Q.Presentation] in
include u in
theorem reverse : Identifies Q P a.symm j.symm where
  tangent t := by
    apply (show Function.Injective j from j.injective)
    have ht : coordinateTangentMap a.toBialgHom
        (coordinateTangentMap a.symm.toBialgHom t) = t := by
      change ((coordinateTangentMap a.toBialgHom).comp
        (coordinateTangentMap a.symm.toBialgHom)) t = t
      have e : a.symm.toBialgHom.comp a.toBialgHom = BialgHom.id ℂ A :=
        DFunLike.ext _ _ a.symm_apply_apply
      rw [← coordinateTangentMap_comp,e,coordinateTangentMap_id]
      rfl
    rw [LieEquiv.apply_symm_apply,u.tangent,ht]
  adjoint p x := by
    apply (show Function.Injective j from j.injective)
    rw [LieEquiv.apply_symm_apply,u.adjoint,LieEquiv.apply_symm_apply]
    have e : (p.comp a.symm.toBialgHom.toAlgHom).comp a.toBialgHom.toAlgHom = p :=
      AlgHom.ext fun y ↦ congrArg p (a.symm_apply_apply y)
    rw [e]

theorem point (X : Representations.{0} P) (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (u.pull hB X).coaction v =
      atPoint (p.comp a.toBialgHom.toAlgHom) X.coaction v := by
  unfold pull
  rw [pairCoordinateTransport_coaction]
  exact pairCoordinate_corestrict_atPoint a.toBialgHom X.coaction p v

theorem harishChandra {X : Representations.{0} P} (hX : X.IsHarishChandra) :
    (u.pull hB X).IsHarishChandra := by
  rw [Representations.isHarishChandra_iff] at hX ⊢
  refine ⟨finite_enveloping_comp_lieEquiv j X.action hX.1,?_⟩
  unfold pull
  rw [pairCoordinateTransport_coaction]
  exact finite_corestriction_equiv a X.coaction hX.2

end Identifies
end ClassicalFPP.SectionTen
