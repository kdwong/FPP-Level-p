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

variable (X : I → h) (hX : ∀ i, IntegralAxis h H (X i))


/-- Root operators preserve the span of the joint integral eigenspaces. -/
theorem stable_integral_weights (Y : L) {v : V}
    (hv : v ∈ Submodule.span ℂ (jointWeights
      (fun i ↦ toEnd ℂ L V (X i).val))) (ha : ∀ i, IntegralAxis h H (X i)) :
    ⁅Y,v⁆ ∈ Submodule.span ℂ (jointWeights
      (fun i ↦ toEnd ℂ L V (X i).val)) := by
  let U := Submodule.span ℂ (jointWeights (fun i ↦ toEnd ℂ L V (X i).val))
  change ⁅Y,v⁆ ∈ U
  induction hv using Submodule.span_induction with
  | zero => rw [lie_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [lie_add]; exact U.add_mem hx hy
  | smul z x _ hx => rw [lie_smul]; exact U.smul_mem z hx
  | mem x hx =>
    obtain ⟨m,hm⟩ := hx
    let f : L →ₗ[ℂ] V := (toEnd ℂ L V).toLinearMap.flip x
    have ht : (⊤ : Submodule ℂ L) ≤ U.comap f := by
      have ht' := LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ h L)
      rw [← ht']
      apply iSup_le
      intro χ Z hZ
      have hroot : Z ∈ rootSpace h (χ : h → ℂ) := hZ
      change ⁅Z,x⁆ ∈ U
      apply Submodule.subset_span
      choose n hn using fun i ↦ (ha i).weight χ
      refine ⟨fun i ↦ n i + m i,fun i ↦ ?_⟩
      change ⁅(X i).val,⁅Z,x⁆⁆ = _
      have hi : ⁅(X i).val,x⁆ = (m i : ℂ) • x := hm i
      have hχ : ⁅(X i).val,Z⁆ = χ (X i) • Z :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hroot (X i)
      rw [leibniz_lie,hχ,hi,
        smul_lie,lie_smul,hn i,Int.cast_add,add_smul]
    exact ht (show Y ∈ (⊤ : Submodule ℂ L) from trivial)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
