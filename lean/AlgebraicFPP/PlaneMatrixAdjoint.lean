import SharedGK.Modules.Basic
import ClassicalFPP.ConnectedBilinearMap
import ClassicalFPP.RationalFiniteDual
import AlgebraicFPP.PlaneSplitMatrices

/-! The action of the connected compact group in a defining representation. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule TauCeti.Comodule
variable {B g V J : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup V] [Module ℂ V] [Fintype J] [DecidableEq J]
  {P : GKCoordinates B g} (R : P.Presentation)
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (d : TauCeti.Comodule ℂ B V) (b : Basis J ℂ V)

include R hc in
theorem compact_matrix_action (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
    (hd : letI := d
      ∀ D : AlgebraicGroupLieAlgebra ℂ B,
        LinearMap.toMatrix b b (lieAction (B := B) V D) = L (P.inclusion D))
    (k : B →ₐ[ℂ] ℂ) :
    ∃ M : (Matrix J J ℂ)ˣ, ∀ x, L (atPoint k P.adjoint x) * M.val = M.val * L x := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := d
  let e := LinearMap.toMatrixAlgEquiv b
  let ρ := e.symm.toLieEquiv.toLieHom.comp L
  have h (x : g) : e (ρ x) = L x := e.apply_symm_apply _
  have he (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
      LinearMap.tensorComponent (tangentFunctional B D) (d.coact v) = ρ (P.inclusion D) v := by
    have ht : lieAction (B := B) V D = ρ (P.inclusion D) :=
      e.injective ((hd D).trans (h _).symm)
    exact LinearMap.congr_fun ht v
  have hcov (x : g) (v : V) :
      ρ (atPoint k P.adjoint x) (atPoint k d v) = atPoint k d (ρ x v) := by
    refine bilinear_equivariant_of_connected R.separates hc P.adjoint d d ρ.toLinearMap ?_ k x v
    intro D X w
    change ρ _ w + ρ X _ = _
    have hx : LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact X) =
        ⁅P.inclusion D,X⁆ := R.adjoint_differential D X
    rw [hx,ρ.map_lie,he,he]
    change (ρ (P.inclusion D) (ρ X w) - ρ X (ρ (P.inclusion D) w)) + _ =
      ρ (P.inclusion D) (ρ X w)
    exact sub_add_cancel _ _
  let a : WithConv (B →ₐ[ℂ] ℂ) := WithConv.toConv k
  let m : (Module.End ℂ V)ˣ :=
    ⟨atPoint a.ofConv d,atPoint (a⁻¹).ofConv d,by
      ext v
      exact (atPoint_convMul d a a⁻¹ v).symm.trans (by rw [mul_inv_cancel,atPoint_convOne]; rfl),by
      ext v
      exact (atPoint_convMul d a⁻¹ a v).symm.trans (by rw [inv_mul_cancel,atPoint_convOne]; rfl)⟩
  refine ⟨Units.map e.toMonoidHom m, fun x ↦ ?_⟩
  change L _ * e m.val = e m.val * L _
  rw [← h,← h x,← map_mul,← map_mul]
  exact congrArg e (LinearMap.ext (hcov x))

#print axioms compact_matrix_action
end ClassicalFPP.OrdinaryGrading
