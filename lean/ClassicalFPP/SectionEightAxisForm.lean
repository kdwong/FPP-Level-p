import ClassicalFPP.SectionEightPlaneFunctionals
import ClassicalFPP.DualTraceFamilies

/-! The half-trace form represents the individual area functionals by the split axes. -/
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
local notation "I" => Index r δ
local notation "L" => C.defining
local notation "A₀" i:arg => C.splitAxis hd i

def axisForm : (𝔤) →ₗ[ℂ] (𝔤) →ₗ[ℂ] ℂ := (2:ℂ)⁻¹ • tracePair L

theorem axisForm_invariant (D X Y : 𝔤) :
    C.axisForm ⁅D,X⁆ Y = -C.axisForm X ⁅D,Y⁆ := by
  simp only [axisForm,LinearMap.smul_apply,tracePair_bracket L D X Y,
    tracePair_symm L ⁅D,Y⁆ X,smul_neg]

private theorem axis_positive_zero (a b : Fin n) (Y : alternating (Fin n)) :
    tracePair L (C.positivePlane a b) (C.offDiagonal (Y,0)) = 0 := by
  change ((C.phi (C.positivePlane a b)).val * (C.phi (C.offDiagonal (Y,0))).val).trace = _
  rw [positivePlane,C.phi.apply_symm_apply,paired_trace_entry,C.offDiagonal_matrix]
  change 2 * (-(0:ℂ)) = 0
  ring

private theorem axis_negative_zero (a b : Fin n) (Y : alternating (Fin n)) :
    tracePair L (C.negativePlane a b) (C.offDiagonal (0,Y)) = 0 := by
  change ((C.phi (C.negativePlane a b)).val * (C.phi (C.offDiagonal (0,Y))).val).trace = _
  rw [negativePlane,C.phi.apply_symm_apply,paired_trace_entry,C.offDiagonal_matrix]
  change 2 * (0:ℂ) = 0
  ring

theorem axisForm_exterior (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (i : Fin r) (B : alternating I) :
    C.axisForm (A₀ i) (C.exteriorDirection hd ε B) = areaDual δ (Pi.single i 1) B := by
  have he : tracePair L (C.oppositePlane hd ε i) (C.exteriorDirection hd ε B) =
      2 * areaDual δ (Pi.single i 1) B := C.trace_opposite hd ε hs i B
  change (2:ℂ)⁻¹ * tracePair L (A₀ i) (C.exteriorDirection hd ε B) = _
  rw [splitAxis,map_add,LinearMap.add_apply]
  rcases hs with rfl|rfl
  · rw [oppositePlane,if_pos rfl] at he
    rw [he,splitPositive,C.exteriorDirection_pos,C.axis_positive_zero,zero_add]
    ring
  rw [oppositePlane,if_neg (by norm_num : (-1:ℝ) ≠ 1)] at he
  rw [he,splitNegative,C.exteriorDirection_neg,C.axis_negative_zero,add_zero]
  ring

end ClassicalFPP.SectionEight.StarCoordinates
