import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableTensorWeights

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)


/-- Restrict a rational Lie algebra representation to the subgroup on
which it is given by an algebraic action. -/
theorem occursOn_of_action {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (c : TauCeti.Comodule ℂ B V)
    (hd : letI := c
          ∀ D, d (j D) = lieAction V D) (μ : Module.Dual ℂ h)
    (v : V) (hv : v ≠ 0) (hw : ∀ t : h, d t.val v = μ t • v)
    (hn : ∀ x : positiveRootSubalgebra h H, d x.val v = 0) : OccursOn j h H μ := by
  letI : LieRingModule L V := LieRingModule.compLieHom V d
  letI : LieModule ℂ L V := LieModule.compLieHom V d
  letI := c
  exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨c,fun D w ↦ DFunLike.congr_fun (hd D).symm w⟩,v,hv,
    (LieModule.mem_weightSpace _ _).mpr hw,fun X hX ↦ hn ⟨X,hX⟩⟩

theorem occursOn_of_GK {P : GKCoordinates B L} [P.Presentation]
    (T : Representations.{0} P) [Module.Finite ℂ T.V]
    (μ : Module.Dual ℂ h) (v : T.V) (hv : v ≠ 0)
    (hw : ∀ t : h, T.action t.val v = μ t • v)
    (hn : ∀ x : positiveRootSubalgebra h H, T.action x.val v = 0) :
    OccursOn P.inclusion h H μ :=
  occursOn_of_action P.inclusion h H T.action T.coaction T.differential μ v hv hw hn

end InvariantDifferentials
end ABPTV
end ClassicalFPP
