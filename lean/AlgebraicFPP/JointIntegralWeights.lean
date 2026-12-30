import SharedGK.Modules.Basic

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

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- Simultaneous eigenvectors with integer eigenvalues, including zero. -/
def jointWeights (u : I → Module.End ℂ V) : Set V :=
  {v | ∃ m : I → ℤ, ∀ i, u i v = (m i : ℂ) • v}

end InvariantDifferentials
end ABPTV
end ClassicalFPP
