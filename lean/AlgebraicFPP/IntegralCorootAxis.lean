import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralCartanAxis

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

open LieModule
variable {I L V : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)

/-- The coroot of either sign is an integral direction. -/
theorem IntegralAxis.of_root (hreg : ∀ α : h.root, (α.val H).re ≠ 0) (α : h.root) :
    IntegralAxis h H (IsKilling.coroot α.val) := by
  classical
  rcases (hreg α).lt_or_gt with hneg | hpos
  · have hn : (-α.val).IsNonZero := by
      intro hz
      apply hreg α
      have e : -(α.val H) = 0 := congrFun hz H
      rw [neg_eq_zero.mp e,Complex.zero_re]
    let β : h.root := ⟨-α.val,by simpa only [LieSubalgebra.root,Finset.mem_filter,
      Finset.mem_univ,true_and] using hn⟩
    have hb : 0 < (β.val H).re := by
      change 0 < (-α.val H).re
      rw [Complex.neg_re]
      exact neg_pos.mpr hneg
    have hh := (IntegralAxis.coroot β hb).neg
    change IntegralAxis h H (-IsKilling.coroot (-α.val)) at hh
    rwa [IsKilling.coroot_neg,neg_neg] at hh
  · exact IntegralAxis.coroot α hpos

end InvariantDifferentials
end ABPTV
end ClassicalFPP
