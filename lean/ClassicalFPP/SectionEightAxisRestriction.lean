import ClassicalFPP.SectionEightAxisPowerTraces
import AlgebraicFPP.InvariantTracePower

/-! Power sums as restrictions of adjoint-invariant polynomials. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
local notation "M" i:arg => C.defining (A₀ i)
local notation "φ" => C.axisSection hd
open ABPTV DualTraceFamilies

def axisRepresentation : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (J → ℂ) where
  toLinearMap := Matrix.toLinAlgEquiv'.toLinearMap.comp C.defining.toLinearMap
  map_lie' := by
    intro X Y
    change Matrix.toLinAlgEquiv' (C.defining ⁅X,Y⁆) =
      ⁅Matrix.toLinAlgEquiv' (C.defining X),Matrix.toLinAlgEquiv' (C.defining Y)⁆
    rw [LieHom.map_lie,Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]

theorem axis_even_restriction (m : ℕ) :
    PowerSums.power (ι := Fin r) (2*m) ∈
      Algebra.adjoin ℂ (restrictedInvariants (φ) : Set ((Fin r → ℂ) → ℂ)) := by
  let B := Algebra.adjoin ℂ (restrictedInvariants (φ) : Set ((Fin r → ℂ) → ℂ))
  cases m with
  | zero =>
    have h : PowerSums.power (ι := Fin r) (2*0) =
        algebraMap ℂ ((Fin r → ℂ) → ℂ) (∑ _ : Fin r, (1 : ℂ)) := by
      funext x
      change ∑ i, x i ^ (2*0 : ℕ) = ∑ _ : Fin r, (1 : ℂ)
      simp
    exact h.symm ▸ B.algebraMap_mem _
  | succ m =>
    let d := 2*(m+1)
    let T := fun x ↦ LinearMap.trace ℂ (J → ℂ) ((C.axisRepresentation ((φ) x)) ^ d)
    have ht : T ∈ B := Algebra.subset_adjoin (trace_power_mem (φ) C.axisRepresentation d)
    have h : (4:ℂ)⁻¹ • T = PowerSums.power (ι := Fin r) (2*(m+1)) := by
      funext x
      rw [Pi.smul_apply,smul_eq_mul]
      change (4:ℂ)⁻¹ * LinearMap.trace ℂ (J → ℂ)
        ((Matrix.toLinAlgEquiv' (C.defining ((φ) x))) ^ d) = _
      rw [← map_pow]
      change (4:ℂ)⁻¹ * LinearMap.trace ℂ (J → ℂ)
        (Matrix.toLin' (C.defining ((φ) x) ^ (2*(m+1)))) = _
      rw [Matrix.trace_toLin'_eq,C.axis_power_trace,inv_mul_cancel_left₀ (by norm_num : (4:ℂ) ≠ 0)]
    exact h ▸ B.smul_mem ht (4:ℂ)⁻¹

end ClassicalFPP.SectionEight.StarCoordinates
