import ClassicalFPP.SectionEightDifferenceSupport
import ClassicalFPP.SectionEightActiveWall
import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.CartanTraceInvariant

/-! The positive projection of the compact orbit of the active
difference consists of traceless self-adjoint involutions. -/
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

include hS in
theorem orbit_commutes : (F).axis * L (σ (H)) = L (σ (H)) * (F).axis := by
  have h := congrArg (atPoint p P.adjoint) (C.axis_difference_commutes hd a b)
  rw [atPoint_lie p P.adjoint P.preservesBracket,hS,map_zero] at h
  have he := congrArg C.defining h
  rw [LieHom.map_lie,map_zero,C.defining_axis_sum hd a b hab,Ring.lie_def] at he
  exact sub_eq_zero.mp he

include hT in
theorem orbit_support :
    (F).axis * (F).axis * L (σ (H)) = L (σ (H)) := by
  have h := congrArg (atPoint p P.adjoint) (C.double_bracket_difference hd a b hab)
  rw [atPoint_lie p P.adjoint P.preservesBracket,atPoint_lie p P.adjoint P.preservesBracket,
    hT,map_smul] at h
  have he := congrArg C.defining h
  rw [LieHom.map_lie,LieHom.map_lie,C.defining_coroot_sum hd a b hab,map_smul,
    Ring.lie_def,Ring.lie_def] at he
  exact (F).active_support _ he

include hA hK hS in
theorem orbit_traceless : X ∈ traceless := by
  apply (F).project_noncompact (C.defining_skew _)
  · rw [← C.defining_theta,P.complexificationTheta_atPoint hA,map_sub,
      C.splitAxis_theta,C.splitAxis_theta,show -C.splitAxis hd a - -C.splitAxis hd b =
        -(C.splitAxis hd a - C.splitAxis hd b) by abel,map_neg,map_neg]
  have ht := P.trace_invariant hA hK C.defining p (A₀) (H)
  rw [hS] at ht
  conv_lhs at ht => rw [C.defining_axis_sum hd a b hab]
  exact ht.trans (C.trace_axis_difference hd a b hab).1

include hA hK hS hT in
theorem orbit_trace_pair (Y : 𝔤) :
    2 * (π (σ Y) * X).trace = tracePair L Y (H) := by
  have h := (F).trace_project_product (C.defining_skew (σ (H))) (C.defining_skew (σ Y))
    (C.orbit_commutes hd a b hab p hS) (C.orbit_support hd a b hab p hT)
  exact h.trans (P.trace_invariant hA hK C.defining p Y (H))

include hA hK hS hT in
theorem orbit_trace_square : (X * X).trace = 4 := by
  have ht := C.orbit_trace_pair hd a b hab hA hK p hS hT (H)
  rw [(C.trace_axis_difference hd a b hab).2] at ht
  linear_combination ht / 2

include hA hK hS hT in
theorem orbit_square : X * X = 1 :=
  square_of_trace (C.orbit_traceless hd a b hab hA hK p hS)
    (C.orbit_trace_square hd a b hab hA hK p hS hT)

include hA hK hS in
theorem orbit_trace (Y : 𝔤) :
    2 * (π (σ Y)).trace = tracePair L (A₀) Y := by
  have ht := P.trace_invariant hA hK C.defining p (A₀) Y
  rw [hS] at ht
  conv_lhs at ht => rw [C.defining_axis_sum hd a b hab]
  exact ((F).trace_project (C.defining_skew _)).trans ht

end ClassicalFPP.SectionEight.StarCoordinates
