import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRegular

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Finset
variable {K J : Type} [Group K] [Group J] (F : ComplexAffineGroup J)
  (q : K × ℂˣ →* J) {n : ℕ} {ζ : ℂˣ}

/-- Products of functions of pure scalar weight have the sum of the
two weights. -/
theorem homogeneous_mul {x y : F.Coord} (hx : Homogeneous F q x)
    (hy : Homogeneous F q y) : Homogeneous F q (x * y) := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  refine ⟨r+s,fun j t ↦ ?_⟩
  rw [map_mul,hr,hs,map_mul,zpow_add,Units.val_mul]
  ring

private theorem span_mul {x y : F.Coord}
    (hx : x ∈ Submodule.span ℂ {a | Homogeneous F q a})
    (hy : y ∈ Submodule.span ℂ {a | Homogeneous F q a}) :
    x * y ∈ Submodule.span ℂ {a | Homogeneous F q a} := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | mem y hy => exact Submodule.subset_span (homogeneous_mul F q hx hy)

/-- It suffices to check the weight condition on generators of the
coordinate algebra, such as matrix entries and the inverse determinant. -/
theorem homogeneous_span (s : Set F.Coord) (hs : Algebra.adjoin ℂ s = ⊤)
    (h : ∀ x ∈ s, Homogeneous F q x) (b : F.Coord) :
    b ∈ Submodule.span ℂ {x | Homogeneous F q x} := by
  have hb : b ∈ Algebra.adjoin ℂ s := by rw [hs]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | algebraMap r =>
    apply Submodule.subset_span
    exact ⟨0,fun j t ↦ by rw [AlgHom.commutes,AlgHom.commutes,zpow_zero,Units.val_one,one_mul]⟩
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul _ _ _ _ hx hy => exact span_mul F q hx hy

end ABPTV.ScalarCircle
end ClassicalFPP
