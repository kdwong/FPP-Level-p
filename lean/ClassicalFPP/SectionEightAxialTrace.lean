import ClassicalFPP.SectionEightSplitDifferential
import ClassicalFPP.CartanTraceInvariant

/-! The linear forms dual to the split generators. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)
open RationalComodule
variable (hd : n = 2*r+δ)

/-- The $i$th projection is one on its own split generator and zero
on the other generators and the compact Lie algebra. -/
def axial : (𝔤) →ₗ[ℂ] (Fin r → ℂ) :=
  LinearMap.pi fun i ↦ (4:ℂ)⁻¹ • tracePair L (C.splitAxis hd i)

theorem axial_apply (Y : 𝔤) (i : Fin r) :
    C.axial hd Y i = tracePair L (C.splitAxis hd i) Y / 4 := by
  change (4:ℂ)⁻¹ * tracePair L (C.splitAxis hd i) Y = _
  rw [div_eq_mul_inv,mul_comm]

theorem axial_compact (Y : P.k) : C.axial hd Y.val = 0 := by
  funext i
  have h := C.direction_compact hd (Pi.single i 1) Y
  simp [DualTraceFamilies.direction,Pi.single_apply,ite_smul] at h
  rw [axialDirection,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  rw [C.axial_apply,(mul_eq_zero.mp h).resolve_left (by norm_num),zero_div]
  <;> rfl

theorem direction_axial (y : Fin r → ℂ) (Y : 𝔤) :
    tracePair L (DualTraceFamilies.direction (C.axialDirection hd) y) Y =
      ∑ i, (2 * y i) * C.axial hd Y i := by
  rw [DualTraceFamilies.direction,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,C.axial_apply,axialDirection,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
include hA hK in
theorem axial_fixed (Y : 𝔤) (i : Fin r)
    (hi : σ (C.splitAxis hd i) = C.splitAxis hd i) :
    C.axial hd (σ Y) i = C.axial hd Y i := by
  have h := P.trace_invariant hA hK L p (C.splitAxis hd i) Y
  rw [hi] at h
  rw [C.axial_apply,C.axial_apply]
  exact congrArg (· / (4:ℂ)) h

end ClassicalFPP.SectionEight.StarCoordinates
