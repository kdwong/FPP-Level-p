import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CyclicAdmissible
import AlgebraicFPP.Symplectic.CyclicSimple

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open RationalComodule Langlands.HarishChandra
variable {B : Type} [CommRing B] [Bialgebra ℂ B]
  (P : GKCoordinates B g)

/-- The Lie bracket identity is the infinitesimal equivariance of the action map. -/
theorem infinitesimal_covariance (c : TauCeti.Comodule ℂ B V)
    (had : letI := P.adjoint; ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ x : g,
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
    (hd : letI := c; ∀ D : AlgebraicGroupLieAlgebra ℂ B, r (P.inclusion D) = lieAction _ D) :
    letI := P.adjoint
    letI := c
    letI := tensor ℂ B g V
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (w : g ⊗[ℂ] V),
      TensorProduct.lift r.toLinearMap (lieAction _ D w) =
        lieAction V D (TensorProduct.lift r.toLinearMap w) := by
  let _ := P.adjoint
  let _ := c
  let _ := tensor ℂ B g V
  intro D w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x p =>
    rw [lieAction_apply, differential_tensor, had D, map_add, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change r ⁅P.inclusion D, x⁆ p + r x (lieAction _ D p) = lieAction _ D (r x p)
    rw [← hd D, LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, sub_add_cancel]

variable [R : P.Presentation]

/-- The two actions on the given vector space define an algebraic
Harish–Chandra module when they are compatible, jointly simple and
have finite compact multiplicities. -/
def harishChandra (c : TauCeti.Comodule ℂ B V)
    (h : P.Equations c r) (hs : JointlySimple c r) (hf : FiniteTypeMultiplicities c) :
    HC.{0} R.pair := by
  let X : GK.{0} R.pair := Representations.ofCoefficients (P := P) (ModuleCat.of ℂ V)
    r c ((P.compatible_iff c r).mpr h)
  have hX : Representations.coaction (P := P) X = c :=
    Representations.coaction_ofCoefficients (P := P) (ModuleCat.of ℂ V) r c ((P.compatible_iff c r).mpr h)
  have hx : Representations.IsIrreducible (P := P) X := by
    change JointlySimple (Representations.coaction (P := P) X) r
    rw [hX]
    exact hs
  refine ⟨X, X.isHC_iff.mpr ((Representations.isHC_iff_of_simple (P := P) X hx).mpr ?_)⟩
  rw [hX]
  exact hf

theorem harishChandra_coaction (c : TauCeti.Comodule ℂ B V)
    (h : P.Equations c r) (hs : JointlySimple c r) (hf : FiniteTypeMultiplicities c) :
    Representations.coaction (P := P) (harishChandra r P c h hs hf).obj = c :=
  Representations.coaction_ofCoefficients (P := P) (ModuleCat.of ℂ V) r c ((P.compatible_iff c r).mpr h)

end ClassicalFPP.CyclicSpace
