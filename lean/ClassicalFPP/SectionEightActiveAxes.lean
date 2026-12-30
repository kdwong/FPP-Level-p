import ClassicalFPP.SectionEightActiveEmbedding

/-! The sum, difference, and compact coroot for the two active planes. -/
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

theorem defining_positive (j : Fin r) :
    C.defining (C.splitPositive hd j) =
      fromBlocks 0 (basic (planeFirst hd j) (planeSecond hd j)).val 0 0 := by
  change (C.phi (C.splitPositive hd j)).val = _
  rw [splitPositive,← C.offDiagonal_positive,C.offDiagonal_matrix]
  rw [show (0 : alternating (Fin n)).val = 0 from rfl,neg_zero]

theorem defining_negative (j : Fin r) :
    C.defining (C.splitNegative hd j) =
      fromBlocks 0 0 (-(basic (planeFirst hd j) (planeSecond hd j)).val) 0 := by
  change (C.phi (C.splitNegative hd j)).val = _
  rw [splitNegative,← C.offDiagonal_negative,C.offDiagonal_matrix]
  rfl

theorem defining_axis (j : Fin r) :
    C.defining (C.splitAxis hd j) =
      let B := (basic (planeFirst hd j) (planeSecond hd j)).val
      fromBlocks 0 B (-B) 0 := by
  rw [splitAxis,map_add,C.defining_positive,C.defining_negative,fromBlocks_add,
    zero_add,zero_add,add_zero]

variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)

theorem defining_positive_sum : C.defining (E₀) = fromBlocks 0 (F).form 0 0 := by
  rw [map_add,C.defining_positive,C.defining_positive,fromBlocks_add,pairFrame_form,zero_add]

theorem defining_negative_sum : C.defining (F₀) = fromBlocks 0 0 (-(F).form) 0 := by
  rw [map_add,C.defining_negative,C.defining_negative,fromBlocks_add,pairFrame_form,
    zero_add,neg_add]

theorem defining_axis_sum : C.defining (A₀) = (F).axis := by
  rw [map_add,C.defining_axis,C.defining_axis,Frame.axis,pairFrame_form]
  simp only [fromBlocks_add,zero_add,neg_add]

theorem defining_axis_difference :
    C.defining (H) = fromBlocks 0 ((F).extend (Active.difference * Ω))
      (-((F).extend (Active.difference * Ω))) 0 := by
  rw [map_sub,C.defining_axis,C.defining_axis,Frame.extend,pairFrame_difference]
  simp only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,zero_add,neg_neg,neg_add]

theorem project_axis_difference : C.project (F) (H) = Active.difference := by
  rw [C.project_apply,C.defining_axis_difference hd a b hab]
  exact (F).project_difference

include hab in
theorem opposite_plane_commute :
    ⁅C.splitPositive hd a,C.splitNegative hd b⁆ = 0 := by
  apply C.defining_injective
  rw [LieHom.map_lie,map_zero,Ring.lie_def,C.positive_product_other hd a b hab,
    C.negative_product_other hd b a hab.symm,sub_zero]

include hab in
theorem active_coroot_bracket : ⁅E₀,F₀⁆ = T₀ := by
  rw [add_lie,lie_add,lie_add,(C.split_triple hd a).lie_e_f,
    (C.split_triple hd b).lie_e_f,C.opposite_plane_commute hd a b hab,
    C.opposite_plane_commute hd b a hab.symm,zero_add,add_zero]

theorem defining_coroot_sum : C.defining (T₀) = (F).coroot := by
  rw [← C.active_coroot_bracket hd a b hab,LieHom.map_lie,
    C.defining_positive_sum hd a b hab,C.defining_negative_sum hd a b hab,Ring.lie_def]
  simp only [Frame.coroot,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,
    Matrix.neg_mul,(F).form_square,neg_neg,neg_zero,zero_add,add_zero,sub_eq_add_neg,
    fromBlocks_neg,fromBlocks_add]

end ClassicalFPP.SectionEight.StarCoordinates
