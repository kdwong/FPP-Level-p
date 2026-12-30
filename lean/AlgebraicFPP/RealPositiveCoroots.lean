import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalAxes
import AlgebraicFPP.CompactHighestIntegral

/-! The positive compact coroots for the real general linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem sum_coroot_eq {i j : Fin n} (h : i < j) (α : D.h.root)
    (he : α.val.toLinear = weight C.q (axis i + axis j)) :
    D.coroot α = C.axes i + C.axes j := by
  obtain ⟨d,hd⟩ := C.traceCoordinates.coroot_line α he
  change ∀ k, C.q (D.coroot α) k = d * ((axis i + axis j) k : ℂ) at hd
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,map_add,LinearMap.add_apply,C.axis_eval,C.axis_eval,hd,hd] at hn
  simp [axis,Pi.single_apply,h.ne,h.ne.symm] at hn
  have h1 : d = 1 := by linear_combination hn / 2
  apply C.q.injective
  funext k
  rw [map_add,Pi.add_apply,C.axes_apply,C.axes_apply,hd,h1]
  simp [axis,Pi.single_apply,eq_comm,apply_ite Complex.ofReal]

theorem short_coroot_eq (i : Fin n) (α : D.h.root)
    (he : α.val.toLinear = weight C.q (axis i)) : D.coroot α = (2 : ℂ) • C.axes i := by
  obtain ⟨d,hd⟩ := C.traceCoordinates.coroot_line α he
  change ∀ k, C.q (D.coroot α) k = d * ((axis i) k : ℂ) at hd
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,C.axis_eval,hd] at hn
  have hd' : d = 2 := by simpa [axis] using hn
  apply C.q.injective
  funext k
  rw [map_smul,Pi.smul_apply,smul_eq_mul,C.axes_apply,hd,hd']
  simp [axis,Pi.single_apply,eq_comm,apply_ite Complex.ofReal]

theorem positive_difference {i j : Fin n} (h : i < j) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧ D.coroot α = C.axes i - C.axes j := by
  obtain ⟨α,he⟩ := C.difference_root h.ne
  refine ⟨α,(C.compact_chamber α).mp ?_,C.difference_coroot_eq h α he⟩
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) C.regularElement).re
  rw [he,map_sub]
  change 0 < ((C.x i - C.x j) C.regularElement).re
  rw [LinearMap.sub_apply,Complex.sub_re,C.regular_axis,C.regular_axis]
  exact sub_pos.mpr (planeOrder_anti h)

theorem positive_sum {i j : Fin n} (h : i < j) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧ D.coroot α = C.axes i + C.axes j := by
  obtain ⟨α,he⟩ := C.sum_root h.ne
  refine ⟨α,(C.compact_chamber α).mp ?_,C.sum_coroot_eq h α he⟩
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) C.regularElement).re
  rw [he,map_add]
  change 0 < ((C.x i + C.x j) C.regularElement).re
  rw [LinearMap.add_apply,Complex.add_re,C.regular_axis,C.regular_axis]
  exact add_pos (planeOrder_pos _) (planeOrder_pos _)

theorem positive_short (ho : odd = true) (i : Fin n) :
    ∃ α : D.h.root, 0 < (α.val D.positiveElement).re ∧ D.coroot α = (2 : ℂ) • C.axes i := by
  obtain ⟨α,he⟩ := C.short_root ho i
  refine ⟨α,(C.compact_chamber α).mp ?_,C.short_coroot_eq i α he⟩
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) C.regularElement).re
  rw [he]
  change 0 < (C.x i C.regularElement).re
  rw [C.regular_axis]
  exact planeOrder_pos _

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
