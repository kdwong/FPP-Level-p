import ClassicalFPP.SectionEightAxialTrace
import ClassicalFPP.SectionEightActiveOrbit
import ClassicalFPP.SectionEightSplitDifferential

/-! The two normalized diagonal traces in the adjacent exchange. -/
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

theorem axial_axis (j i : Fin r) :
    C.axial hd (C.splitAxis hd j) i = if i = j then 1 else 0 := by
  rw [C.axial_apply,C.trace_axes]
  split <;> norm_num

include hA hK hS in
theorem axial_sum_fixed (Y : 𝔤) :
    C.axial hd (σ Y) a + C.axial hd (σ Y) b = C.axial hd Y a + C.axial hd Y b := by
  have h : tracePair L (σ (A₀)) (σ Y) = tracePair L (A₀) Y :=
    P.trace_invariant hA hK L p _ _
  rw [hS,map_add,LinearMap.add_apply,LinearMap.add_apply] at h
  simp only [C.axial_apply,← add_div,h]

include hA hK hS hT in
theorem orbit_trace_first (Y : 𝔤) :
    (π (σ Y) * X).trace + (π (σ Y)).trace =
      2 * (Fintype.card (Fin 2) : ℂ) * C.axial hd Y a := by
  have ht := C.orbit_trace_pair hd a b hab hA hK p hS hT Y
  have hu := C.orbit_trace hd a b hab hA hK p hS Y
  rw [tracePair_symm L Y,map_sub (tracePair L),LinearMap.sub_apply] at ht
  rw [map_add (tracePair L),LinearMap.add_apply] at hu
  rw [C.axial_apply,Fintype.card_fin,Nat.cast_ofNat]
  linear_combination (ht + hu) / 2

end ClassicalFPP.SectionEight.StarCoordinates
