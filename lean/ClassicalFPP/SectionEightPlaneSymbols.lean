import ClassicalFPP.SectionEightPlaneProducts
import ClassicalFPP.OddTracePowers
import ClassicalFPP.TraceCovariantLeading
import ClassicalFPP.PairedTraceDuality
import ClassicalFPP.ShiftedAlternantPowers

/-! Highest terms for the exterior squares in type D. -/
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
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice
local notation "E" i:arg => C.defining (C.splitPositive hd i)
local notation "F" i:arg => C.defining (C.splitNegative hd i)
local notation "A₀" i:arg => C.defining (C.splitAxis hd i)
open DualTraceFamilies ShiftedAlternant

/-- The trace-dual of the functional taking value two on its own
axis and zero on the other axes. -/
def axialDirection (j : Fin r) : 𝔤 := (1/2 : ℂ) • C.splitAxis hd j

theorem trace_axis (i j : Fin r) :
    tracePair C.defining (C.axialDirection hd i) (C.splitAxis hd j) =
      if i = j then 2 else 0 := by
  change (C.defining (C.axialDirection hd i) * A₀ j).trace = _
  rw [axialDirection,map_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have hs : A₀ i = E i + F i := by rw [splitAxis,map_add]
  rw [hs,Matrix.add_mul]
  by_cases h : i = j
  · subst j
    rw [hs,Matrix.mul_add,Matrix.mul_add,C.positive_product,C.negative_product,zero_add,
      add_zero,trace_add,trace_mul_comm (F i),C.positive_negative_trace]
    norm_num
  rw [C.positive_axis_other hd i j (Ne.symm h),C.negative_axis_other hd i j (Ne.symm h)]
  simp [h]

theorem defining_direction (x : Fin r → ℂ) :
    C.defining (direction (C.axialDirection hd) x) = ∑ i, (x i * (1/2:ℂ)) • A₀ i := by
  simp only [direction,axialDirection,map_sum,map_smul,smul_smul]

theorem odd_plane_trace (x : Fin r → ℂ) (i : Fin r) (ε : ℝ) (k : ℕ) :
    (C.defining (if ε = 1 then C.splitPositive hd i else C.splitNegative hd i) *
      (C.defining (direction (C.axialDirection hd) x))^(2*k+1)).trace =
      (2 * (1/2:ℂ)^(2*k+1)) * x i ^ (2*k+1) := by
  have he : E i * A₀ i = E i * F i := by
    rw [splitAxis,map_add,Matrix.mul_add,C.positive_product,zero_add]
  have hf : F i * A₀ i = F i * E i := by
    rw [splitAxis,map_add,Matrix.mul_add,C.negative_product,add_zero]
  let y (j : Fin r) := x j * (1/2:ℂ)
  have ht : (2 * (1/2:ℂ)^(2*k+1)) * x i ^ (2*k+1) = 2 * y i ^ (2*k+1) := by
    rw [show y i = x i * (1/2 : ℂ) from rfl,mul_pow,mul_assoc,mul_comm ((1/2:ℂ)^(2*k+1))]
  rw [C.defining_direction,ht]
  split
  · exact odd_trace_power (fun j ↦ A₀ j) y i (E i) (F i) he hf
      (C.positive_axis_other hd i) (C.negative_axis_other hd i)
      (C.positive_negative_triple hd i) (C.positive_negative_trace hd i) k
  exact odd_trace_power (fun j ↦ A₀ j) y i (F i) (E i) hf he
    (C.negative_axis_other hd i) (C.positive_axis_other hd i)
    (C.negative_positive_triple hd i)
    ((trace_mul_comm _ _).trans (C.positive_negative_trace hd i)) k

/-- Dual trace families in the original Lie algebra. -/
def planeFamilies : DualTraceFamilies C.defining (J × J) :=
  pairedTraceFamilies opposite opposite_twice C.phi

/-- The coefficient matrix for odd covariants evaluated at the
individual exterior directions, before specialization of the exponents. -/
def planePolynomial (K : J × J → 𝔤) (c : J × J → ℂ) (ε : ℝ) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) ℂ) :=
  Matrix.of fun i j ↦ C.planeFamilies.coefficient (C.axialDirection hd) K c (2*j.val+1)
    (C.defining (if ε = 1 then C.splitPositive hd i else C.splitNegative hd i))

theorem plane_power_columns (K : J × J → 𝔤) (c : J × J → ℂ) (ε : ℝ) :
    PowerColumns true (C.planePolynomial hd K c ε)
      (fun j ↦ 2 * (1/2:ℂ)^(2*j.val+1)) where
  degree i j := by
    simp only [planePolynomial,Matrix.of_apply,powerDegree,↓reduceIte]
    exact C.planeFamilies.coefficient_degree (C.axialDirection hd) K c (2*j.val+1)
      (C.defining (if ε = 1 then C.splitPositive hd i else C.splitNegative hd i))
  nonzero j := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  leading x i j := by
    simp only [planePolynomial,Matrix.of_apply,powerDegree,↓reduceIte,coefficient_leading]
    exact C.odd_plane_trace hd x i ε j.val

end ClassicalFPP.SectionEight.StarCoordinates
