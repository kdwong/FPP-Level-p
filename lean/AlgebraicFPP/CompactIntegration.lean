import SharedGK.Modules.Basic
import ClassicalFPP.RationalLieAction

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

open LieAlgebra
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every finite-dimensional representation of the complexified Lie
algebra integrates on the compact factor after restriction. -/
def IntegratesFinite : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ V),
    ∃ t : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V, letI := t
    ∀ D, lieAction V D = d (P.inclusion D)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
