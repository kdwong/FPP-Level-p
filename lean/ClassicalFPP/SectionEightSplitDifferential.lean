import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightPlaneSymbols
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.TraceParabolicCharacter

/-! The differential of a split character. -/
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
open DualTraceFamilies RationalComodule
variable (x : Fin r → ℂ)
local notation "Hₓ" => direction (C.axialDirection hd) x

theorem direction_central (X : 𝔤) (hX : ⁅C.splitElement hd,X⁆ = 0) :
    ⁅Hₓ,X⁆ = 0 := by
  unfold direction axialDirection
  rw [sum_lie]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [smul_smul,smul_lie (x i * (1/2:ℂ)) (C.splitAxis hd i) X,
      C.splitAxis_central hd hX i,smul_zero]

theorem direction_axis (i : Fin r) :
    tracePair C.defining Hₓ (C.splitAxis hd i) = 2 * x i := by
  rw [direction,map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,LinearMap.smul_apply,C.trace_axis,if_pos rfl,smul_eq_mul,mul_comm]
  · intro j _ hj
    rw [map_smul,LinearMap.smul_apply,C.trace_axis,if_neg hj,smul_zero]
  · simp

theorem direction_compact (Y : P.k) : tracePair C.defining Hₓ Y.val = 0 := by
  rw [direction,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hh := C.plane_signs (planeFirst hd i) (planeSecond hd i)
  have he := tracePair_zero_of_eigen C.defining (C.scalarElement_central Y)
    hh.1 (by norm_num)
  have hf := tracePair_zero_of_eigen C.defining (C.scalarElement_central Y)
    (hh.2.trans (neg_smul (2:ℂ) _).symm) (by norm_num)
  rw [map_smul,LinearMap.smul_apply,axialDirection,map_smul,LinearMap.smul_apply,
    tracePair_symm,splitAxis,splitPositive,splitNegative,map_add,he,hf,add_zero,
    smul_zero,smul_zero]

variable {Q : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}

/-- For each exponent vector, contraction with the corresponding
linear combination of split axes is a character of the parabolic. -/
def splitDifferential (hp : Q = C.splitParabolic hd) : Q →ₗ⁅ℂ⁆ ℂ := by
  subst Q
  exact parabolicTraceCharacter C.defining (C.splitElement hd) Hₓ
    (C.direction_central hd x)

variable (hp : Q = C.splitParabolic hd)

theorem splitDifferential_apply (Y : Q) :
    C.splitDifferential hd x hp Y = tracePair C.defining Hₓ Y.val := by
  subst Q
  rfl

theorem splitDifferential_axis (i : Fin r) (hi : C.splitAxis hd i ∈ Q) :
    C.splitDifferential hd x hp ⟨_,hi⟩ = 2 * x i := by
  rw [C.splitDifferential_apply]
  exact C.direction_axis hd x i

end ClassicalFPP.SectionEight.StarCoordinates
