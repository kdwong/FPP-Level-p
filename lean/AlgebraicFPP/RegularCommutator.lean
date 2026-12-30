import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.RationalRepresentations.Points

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
namespace CompactQuotient

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]

/-- Substitution of a group element in a morphism to the group.
Substitution preserves multiplication in the target group. -/
def substitute (k : Points B) : WithConv (B →ₐ[ℂ] B) →* Points B where
  toFun f := toConv (k.ofConv.comp f.ofConv)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact k.ofConv.commutes (Bialgebra.counitAlgHom ℂ B a)
  map_mul' f g := congrArg toConv (AlgHom.comp_convMul_distrib k.ofConv f g)

def constantPoint (y : Points B) : WithConv (B →ₐ[ℂ] B) :=
  toConv ((Algebra.ofId ℂ B).comp y.ofConv)

theorem substitute_constant (k y : Points B) : substitute k (constantPoint y) = y := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact k.ofConv.commutes (y.ofConv a)

/-- Every coefficient of the commutator with a fixed point is a
regular function on the group. -/
theorem regular_commutator (y : Points B) (b : B) :
    ∃ a : B, ∀ k : Points B, k.ofConv a = (y * k * y⁻¹ * k⁻¹).ofConv b := by
  let t := toConv (AlgHom.id ℂ B)
  let d := constantPoint y * t * (constantPoint y)⁻¹ * t⁻¹
  refine ⟨d.ofConv b,fun k ↦ ?_⟩
  change (substitute k d).ofConv b = _
  have ht : substitute k t = k := rfl
  simp only [d,map_mul,map_inv,substitute_constant,ht]

end CompactQuotient
end ABPTV
end ClassicalFPP
