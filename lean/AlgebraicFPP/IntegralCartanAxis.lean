import SharedGK.Modules.Basic
import AlgebraicFPP.JointIntegralWeights
import AlgebraicFPP.IntegratedHighestWeights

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

/-- A Cartan direction is integral if every weight integral on the
positive coroots has integral value on this direction. -/
def IntegralAxis (T : h) : Prop :=
  ∀ μ : Module.Dual ℂ h, (∀ α : h.root, 0 < (α.val H).re →
    ∃ z : ℤ, μ (IsKilling.coroot α.val) = (z : ℂ)) →
    ∃ z : ℤ, μ T = (z : ℂ)

variable {h H} {T S : h}

theorem IntegralAxis.coroot (α : h.root) (hp : 0 < (α.val H).re) :
    IntegralAxis h H (IsKilling.coroot α.val) :=
  fun _ hm ↦ hm α hp

theorem IntegralAxis.neg (ht : IntegralAxis h H T) : IntegralAxis h H (-T) := by
  intro μ hm
  obtain ⟨z,hz⟩ := ht μ hm
  exact ⟨-z,by rw [map_neg,hz,Int.cast_neg]⟩

theorem IntegralAxis.add (ht : IntegralAxis h H T) (hs : IntegralAxis h H S) :
    IntegralAxis h H (T+S) := by
  intro μ hm
  obtain ⟨z,hz⟩ := ht μ hm
  obtain ⟨w,hw⟩ := hs μ hm
  exact ⟨z+w,by rw [map_add,hz,hw,Int.cast_add]⟩

theorem IntegralAxis.weight (ht : IntegralAxis h H T) (χ : Weight ℂ h L) :
    ∃ z : ℤ, χ T = (z : ℂ) := by
  classical
  by_cases hn : χ.IsNonZero
  · let β : h.root := ⟨χ,by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ,true_and] using hn⟩
    apply ht χ.toLinear
    intro α _
    let R := IsKilling.rootSystem h
    refine ⟨R.pairingIn ℤ β α,?_⟩
    change R.pairing β α = algebraMap ℤ ℂ (R.pairingIn ℤ β α)
    rw [R.algebraMap_pairingIn]
  · have hz : (χ : h → ℂ) = 0 := not_not.mp hn
    exact ⟨0,by rw [hz,Pi.zero_apply, Int.cast_zero]⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
