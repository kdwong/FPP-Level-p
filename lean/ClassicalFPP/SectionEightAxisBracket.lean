import ClassicalFPP.SectionEightAxisRotation
import ClassicalFPP.SectionEightActiveAxes

/-! The difference of two axes is a compact bracket perpendicular to their sum. -/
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

private theorem bracket_twice (K X : G) (h₁ : K * X = -(X * K)) (h₂ : K*K*X = -X) :
    ⁅K,⁅K,X⁆⁆ = (-X-X)+(-X-X) := by
  have h : X * K = -(K * X) := by rw [h₁,neg_neg]
  have h₃ : K * X * K = X := by
    rw [Matrix.mul_assoc,h,Matrix.mul_neg,← Matrix.mul_assoc,h₂,neg_neg]
  have h₄ : ⁅K,K * X⁆ = -X-X := by rw [Ring.lie_def,← Matrix.mul_assoc,h₂,h₃]
  have h₅ : ⁅K,X⁆ = K*X + K*X := by rw [Ring.lie_def,h,sub_neg_eq_add]
  rw [h₅,LieRing.lie_add,h₄]

variable (a b : Fin r) (hab : a ≠ b)
local notation "F" => pairFrame hd a b hab
local notation "E₀" => C.splitPositive hd a + C.splitPositive hd b
local notation "F₀" => C.splitNegative hd a + C.splitNegative hd b
local notation "A₀" => C.splitAxis hd a + C.splitAxis hd b
local notation "H" => C.splitAxis hd a - C.splitAxis hd b
local notation "T₀" => ((C.splitCoroot hd a : P.k) : 𝔤) + ((C.splitCoroot hd b : P.k) : 𝔤)

include hab in
theorem axis_rotation :
    ∃ Y : P.k, ⁅Y.val,A₀⁆ = 0 ∧ ⁅Y.val,⁅Y.val,H⁆⁆ = (-(H)-(H))+(-(H)-(H)) := by
  let K := (F).compact axisTurn
  let Y := C.phi.symm ⟨K,matrix_of_skew K ((F).compact_skew _)⟩
  have he : C.defining Y = K := congrArg Subtype.val (C.phi.apply_symm_apply _)
  have hy : Y ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    apply C.defining_injective
    rw [C.defining_theta,he]
    exact (F).compact_fixed _
  refine ⟨⟨Y,hy⟩,?_,?_⟩
  · apply C.defining_injective
    change C.defining ⁅Y,A₀⁆ = _
    rw [LieHom.map_lie,he,C.defining_axis_sum hd a b hab,map_zero,Ring.lie_def,
      sub_eq_zero]
    exact (F).axisTurn_sum
  apply C.defining_injective
  change C.defining ⁅Y,⁅Y,H⁆⁆ = _
  rw [LieHom.map_lie,LieHom.map_lie,he,map_add,map_sub C.defining (-(H)) (H),map_neg,
    C.defining_axis_difference hd a b hab]
  exact bracket_twice _ _ (F).axisTurn_anticommutes (F).axisTurn_twice

end ClassicalFPP.SectionEight.StarCoordinates
