import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneColumnMatrix
import AlgebraicFPP.RationalMatrixBasis
import AlgebraicFPP.PlaneMatrixAdjoint

/-! The adjoint action in defining coordinates. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneRotation
open RationalComodule CompactFactor TauCeti.Comodule
variable {B g J : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [Fintype J] [DecidableEq J]
    {P : GKCoordinates B g} (R : P.Presentation)
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (c : TauCeti.Comodule ℂ B (J → ℂ))
    (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (hd : ∀ D, deriv c D = L (P.inclusion D))

include R hc hd in
theorem adjoint (k : WithConv (B →ₐ[ℂ] ℂ)) (X : g) :
    L (atPoint k.ofConv P.adjoint X) * array c k = array c k * L X := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  let := c
  let e := LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := J)
  let ρ := e.symm.toLieEquiv.toLieHom.comp L
  have h (x : g) : e (ρ x) = L x := e.apply_symm_apply _
  have he (D : AlgebraicGroupLieAlgebra ℂ B) (v : J → ℂ) :
      LinearMap.tensorComponent (tangentFunctional B D) (c.coact v) = ρ (P.inclusion D) v := by
    have ht : lieAction (B := B) (J → ℂ) D = ρ (P.inclusion D) :=
      e.injective ((hd D).trans (h _).symm)
    exact LinearMap.congr_fun ht v
  change L _ * e (atPoint k.ofConv c) = e (atPoint k.ofConv c) * L X
  rw [←h,←h X,←map_mul,←map_mul]
  apply congrArg e
  apply LinearMap.ext
  intro v
  refine bilinear_equivariant_of_connected R.separates hc P.adjoint c c ρ.toLinearMap ?_
    k.ofConv X v
  intro D Y w
  change ρ _ w + ρ Y _ = _
  have hx : LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact Y) =
      ⁅P.inclusion D,Y⁆ := R.adjoint_differential D Y
  rw [hx,ρ.map_lie,he,he]
  change (ρ (P.inclusion D) (ρ Y w) - ρ Y (ρ (P.inclusion D) w)) + _ =
    ρ (P.inclusion D) (ρ Y w)
  exact sub_add_cancel _ _

#print axioms adjoint
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
