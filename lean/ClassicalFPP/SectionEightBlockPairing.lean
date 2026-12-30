import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.SectionEightPlanePairing
import ClassicalFPP.DualTraceFamilies

/-! Area functionals fixed on a wall of the split chamber. -/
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
variable (d : Fin r → ℝ)
  (hd₀ : ∀ i, 0 ≤ d i)
  (y : Fin r → ℂ) (hy : ∀ i j, d i = d j → y i = y j) (hz : ∀ i, d i = 0 → y i = 0)

/-- Trace against a linear combination of opposite plane vectors. -/
theorem trace_opposite_sum (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (B : alternating I) :
    tracePair C.defining (∑ i, y i • C.oppositePlane hd ε i) (C.exteriorDirection hd ε B) =
      2 * areaDual δ y B := by
  rw [map_sum,LinearMap.sum_apply,areaDual_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change y i * (C.defining (C.oppositePlane hd ε i) *
    C.defining (C.exteriorDirection hd ε B)).trace = _
  rw [C.trace_opposite hd ε hs,areaDual_single,mul_left_comm]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  (h : atPoint p P.adjoint (C.blockElement hd d) = C.blockElement hd d)

include hd₀ hy hz hA hK h in
theorem block_areaDual (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
    (B B' : alternating I) (a : ℂ)
    (he : C.exteriorDirection hd ε B' = a • atPoint p P.adjoint (C.exteriorDirection hd ε B)) :
    areaDual δ y B' = a * areaDual δ y B := by
  have hf := C.point_fixes_blocks hd d hd₀ y hy hz hA hK p h
  let Z := ∑ i, y i • C.oppositePlane hd ε i
  have hZ : atPoint p P.adjoint Z = Z := by
    unfold Z oppositePlane
    by_cases ha : ε = 1
    · simpa only [if_pos ha] using hf.2
    simpa only [if_neg ha] using hf.1
  have ht : tracePair C.defining (atPoint p P.adjoint Z)
      (atPoint p P.adjoint (C.exteriorDirection hd ε B)) =
      tracePair C.defining Z (C.exteriorDirection hd ε B) :=
    P.trace_invariant hA hK C.defining p Z _
  rw [hZ] at ht
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← C.trace_opposite_sum hd y ε hs,he,map_smul,smul_eq_mul,mul_left_comm (2:ℂ),
    ← C.trace_opposite_sum hd y ε hs]
  exact congrArg (a * ·) ht

end ClassicalFPP.SectionEight.StarCoordinates
