import AlgebraicFPP.RealCompactRho

/-! Equality of the squared norms of all coordinate weights. -/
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
local notation "θ" => complexificationLieEquiv P.theta

local notation "B₀" => D.weightForm

theorem difference_coroot_eq {i j : Fin n} (h : i < j) (α : D.h.root)
    (he : α.val.toLinear = weight C.q (axis i - axis j)) : D.coroot α = C.axes i - C.axes j := by
  obtain ⟨d,hd⟩ := C.traceCoordinates.coroot_line α he
  change ∀ k, C.q (D.coroot α) k = d * ((axis i - axis j) k : ℂ) at hd
  have hn : (α.val : Module.Dual ℂ D.h) (D.coroot α) = 2 := D.coroot_normalized α
  rw [he,map_sub,LinearMap.sub_apply,C.axis_eval,C.axis_eval,hd,hd] at hn
  simp [axis,Pi.single_apply,h.ne,h.ne.symm] at hn
  have h1 : d = 1 := by linear_combination hn / 2
  apply C.q.injective
  funext k
  rw [map_sub,Pi.sub_apply,C.axes_apply,C.axes_apply,hd,h1]
  simp [axis,Pi.single_apply,eq_comm,apply_ite Complex.ofReal]

theorem weight_axes (x : Fin n → ℝ) (i : Fin n) :
    weight C.q x (C.axes i) = (x i : ℂ) := by
  rw [← C.axes.dualBasis_repr]
  exact realCoordinateWeightMap_coefficients C.axes.dualBasis x i

theorem axis_pos (i : Fin n) : 0 < B₀ (C.x i) (C.x i) := by
  apply D.positive
  intro he
  have h : C.x i (C.axes i) = 1 := by
    rw [x,C.axis_eval,C.axes_apply,if_pos rfl]
  rw [he,LinearMap.zero_apply] at h
  exact zero_ne_one h

private theorem axis_eq_of_lt {i j : Fin n} (h : i < j) :
    B₀ (C.x i) (C.x i) = B₀ (C.x j) (C.x j) := by
  obtain ⟨a,ha⟩ := C.difference_root h.ne
  have hc := C.difference_coroot_eq h a ha
  have he : a.val.toLinear = C.x i - C.x j := ha.trans (map_sub _ _ _)
  have hi : C.x i (D.coroot a) = 1 := by
    rw [hc,map_sub,x,C.axis_eval,C.axis_eval,C.axes_apply,C.axes_apply,if_pos rfl,
      if_neg h.ne.symm,sub_zero]
  have hr := D.reflection_invariant a (C.x i) (C.x i)
  rw [hi,one_smul,he,sub_sub_cancel] at hr
  exact hr.symm

theorem axes_eq (i j : Fin n) :
    B₀ (C.x i) (C.x i) = B₀ (C.x j) (C.x j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact C.axis_eq_of_lt h
  · rfl
  · exact (C.axis_eq_of_lt h).symm


theorem expand_weight (v : Fin n → ℝ) :
    weight C.q v = ∑ i, v i • C.x i := by
  ext T
  rw [LinearMap.sum_apply,weight_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply,x,C.axis_eval,Complex.real_smul]


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
