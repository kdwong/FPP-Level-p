import ClassicalFPP.SectionEightActiveTrace

/-! Both active diagonal traces are defined on the entire Lie algebra. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open SphericalMoments

theorem trace_difference (B : Block) :
    (B * difference).trace = B.toBlocks₁₁.trace - B.toBlocks₂₂.trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B,difference,fromBlocks_multiply,trace_blocks]
  simp only [Matrix.mul_neg,Matrix.mul_one,Matrix.mul_zero,add_zero,zero_add,
    trace_neg,sub_eq_add_neg]

theorem trace_expand (B : Block) :
    B.trace = B.toBlocks₁₁.trace + B.toBlocks₂₂.trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B,trace_blocks]

end ClassicalFPP.SectionEight.Active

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
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
variable (hS : (atPoint p P.adjoint) (C.splitAxis hd a + C.splitAxis hd b) =
    C.splitAxis hd a + C.splitAxis hd b)
  (hT : (atPoint p P.adjoint) ((C.splitCoroot hd a).val.val + (C.splitCoroot hd b).val.val) =
    (C.splitCoroot hd a).val.val + (C.splitCoroot hd b).val.val)
local notation "π" => C.project (F)
local notation "L" => C.defining
local notation "X" => π (σ (H))
open SphericalMoments

include hA hK in
theorem first_trace (Y : 𝔤) :
    (π Y).toBlocks₁₁.trace / (Fintype.card (Fin 2) : ℂ) = C.axial hd Y a := by
  let u := (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)).ofConv
  have ht := C.orbit_trace_first hd a b hab hA hK u (atPoint_convOne _ _) (atPoint_convOne _ _) Y
  simp only [u,atPoint_convOne,C.project_axis_difference hd a b hab,trace_difference] at ht
  rw [trace_expand (π Y)] at ht
  rw [Fintype.card_fin,Nat.cast_ofNat] at ht ⊢
  linear_combination ht / 4

include hA hK in
theorem second_trace (Y : 𝔤) :
    (π Y).toBlocks₂₂.trace / (Fintype.card (Fin 2) : ℂ) = C.axial hd Y b := by
  have ht := (F).trace_project (C.defining_skew Y)
  rw [← C.defining_axis_sum hd a b hab] at ht
  change 2 * (π Y).trace = tracePair L (A₀) Y at ht
  rw [map_add,LinearMap.add_apply,trace_expand (π Y)] at ht
  have h := C.first_trace hd a b hab hA hK Y
  rw [C.axial_apply,Fintype.card_fin,Nat.cast_ofNat] at h ⊢
  linear_combination ht / 4 - h

end ClassicalFPP.SectionEight.StarCoordinates
