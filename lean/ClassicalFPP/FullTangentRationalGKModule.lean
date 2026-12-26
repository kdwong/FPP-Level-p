import ClassicalFPP.RationalCompactGKModule

/-! A rational representation of an algebraic group whose pair Lie algebra
is its full tangent Lie algebra. -/

noncomputable section

open CategoryTheory LieAlgebra LieModule TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.PairCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (P : PairCoordinates B g)
  (hfull : Function.Bijective P.inclusion)
  (hB : AlgebraicPointsSeparate B)
  (hconj : ∀ (p : WithConv (B →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ B),
      atPoint p.ofConv P.adjoint (P.inclusion D) =
        P.inclusion (conjugateTangent p D))

/-- The specified tangent inclusion identifies the pair Lie algebra
with the tangent Lie algebra of the compact group. -/
def fullTangentEquiv : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective P.inclusion hfull

include hconj in
theorem fullTangentEquiv_atPoint
    (p : WithConv (B →ₐ[ℂ] ℂ)) (Y : g) :
    (P.fullTangentEquiv hfull).symm (atPoint p.ofConv P.adjoint Y) =
      conjugateTangent p ((P.fullTangentEquiv hfull).symm Y) := by
  apply hfull.1
  calc
    P.inclusion ((P.fullTangentEquiv hfull).symm
        (atPoint p.ofConv P.adjoint Y)) =
      atPoint p.ofConv P.adjoint Y :=
        (P.fullTangentEquiv hfull).apply_symm_apply _
    _ = atPoint p.ofConv P.adjoint
        (P.inclusion ((P.fullTangentEquiv hfull).symm Y)) :=
          congrArg (atPoint p.ofConv P.adjoint)
            ((P.fullTangentEquiv hfull).apply_symm_apply Y).symm
    _ = P.inclusion
        (conjugateTangent p ((P.fullTangentEquiv hfull).symm Y)) :=
          hconj p _

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B V)

/-- The differentiated rational action on the identical vector space
is a representation of the full algebraic pair. -/
def fullTangentRationalModule : GKModule.{v} P := by
  letI := c
  let e := P.fullTangentEquiv hfull
  let a : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
    (lieAction V).comp e.symm.toLieHom
  refine ⟨ModuleCat.of ℂ V, a, c, (PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro D
    exact congrArg (lieAction V) (e.symm_apply_apply D)
  · letI := P.adjoint
    letI := tensor ℂ B g V
    refine ⟨⟨TensorProduct.lift a.toLinearMap, ?_⟩, rfl⟩
    apply colinear_of_algebraicPoints hB
    intro p w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add w z hw hz => simp only [map_add, hw, hz]
    | tmul Y v =>
      rw [atPoint_tensor]
      change lieAction V (e.symm (atPoint p P.adjoint Y))
          (atPoint p c v) =
        atPoint p c (lieAction V (e.symm Y) v)
      rw [P.fullTangentEquiv_atPoint hfull hconj (toConv p) Y]
      exact lieAction_conjugate_atPoint c (toConv p) (e.symm Y) v

end ClassicalFPP.PairCoordinates
