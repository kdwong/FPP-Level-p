import ClassicalFPP.SectionEightActiveAxes
import ClassicalFPP.SectionEightPlaneSymbols

/-! The difference of two orthogonal split generators. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)

private theorem diff_lie_sub (X Y Z : 𝔤) :
    ⁅X,Y-Z⁆ = ⁅X,Y⁆ - ⁅X,Z⁆ := lie_sub X Y Z

private theorem diff_lie_neg (X Y : 𝔤) :
    ⁅X,-Y⁆ = -⁅X,Y⁆ := lie_neg X Y

include hab in
private theorem double_bracket_axis :
    ⁅T₀,⁅T₀,C.splitAxis hd a⁆⁆ = (4:ℂ) • C.splitAxis hd a := by
  have h := C.split_triple hd a
  obtain ⟨h₁,h₂⟩ := C.splitCoroot_commute hd a b hab
  have he : ⁅T₀,C.splitPositive hd a⁆ = 2 • C.splitPositive hd a := by
    rw [add_lie,h.lie_h_e_nsmul,← lie_skew _ (C.splitPositive hd a),h₁,neg_zero,add_zero]
  have hf : ⁅T₀,C.splitNegative hd a⁆ = -(2 • C.splitNegative hd a) := by
    rw [add_lie,h.lie_h_f_nsmul,← lie_skew _ (C.splitNegative hd a),h₂,neg_zero,add_zero]
  rw [splitAxis,LieRing.lie_add,he,hf]
  simp only [two_smul,LieRing.lie_add,diff_lie_neg,he,hf]
  module

include hab in
theorem double_bracket_difference : ⁅T₀,⁅T₀,H⁆⁆ = (4:ℂ) • (H) := by
  have h := C.double_bracket_axis hd b a hab.symm
  rw [add_comm ((C.splitCoroot hd b : P.k) : 𝔤)] at h
  rw [diff_lie_sub,diff_lie_sub,C.double_bracket_axis hd a b hab,h,smul_sub]

theorem axis_difference_commutes [IsKilling ℂ (ℂ ⊗[ℝ] g)] : ⁅A₀,H⁆ = 0 := by
  rw [add_lie,lie_sub,lie_sub,C.splitAxis_abelian,C.splitAxis_abelian,
    C.splitAxis_abelian,C.splitAxis_abelian,sub_zero,add_zero]

theorem trace_axes (i j : Fin r) :
    tracePair C.defining (C.splitAxis hd i) (C.splitAxis hd j) = if i = j then 4 else 0 := by
  have h := C.trace_axis hd i j
  rw [axialDirection,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  by_cases he : i = j
  · rw [if_pos he] at h ⊢
    linear_combination 2*h
  rw [if_neg he] at h ⊢
  linear_combination 2*h

include hab in
theorem trace_axis_difference :
    tracePair C.defining (A₀) (H) = 0 ∧ tracePair C.defining (H) (H) = 8 := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,C.trace_axes,
    if_pos rfl,if_neg hab,if_neg hab.symm]
  norm_num

end ClassicalFPP.SectionEight.StarCoordinates
