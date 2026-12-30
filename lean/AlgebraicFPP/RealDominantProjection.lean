import AlgebraicFPP.RealOrthogonalMetric
import AlgebraicFPP.RealAngularOrder
import AlgebraicFPP.CompactMetricProjection

/-! The metric projection for the real special linear group.
The supporting inequalities along the individual coordinate axes
give the variational inequality against an arbitrary dominant weight. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

local notation "B₀" => D.weightForm
local notation "W" => Module.Dual ℂ D.h
open PairedSums

theorem nonnegative_restriction (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (k : Fin n) (hv : Antitone v) (hp : ∀ i, 0 ≤ v i)
    (α : C.fullCartan.h.root) (ha : C.fullCartan.rootBase.IsPos α) :
    0 ≤ B₀ (weight C.q v) ((C.fullCartan.rootSystem.root α).comp C.diagonalInclusion) := by
  obtain ⟨i,j,_,hr⟩ := C.fullCoordinates.roots α
  rw [C.pairing_iff hD hn k v α i j hr]
  have h := (C.fullCartan.rootBase_isPos_iff α).mp ha
  change 0 < (C.fullCartan.rootSystem.root α C.fullCartan.positiveElement).re at h
  rw [hr,LinearMap.sub_apply,Complex.sub_re,sub_pos,C.order_entry,C.order_entry] at h
  exact plane_order hv hp h

/-- The full root from a plane coordinate to its opposite restricts
to twice the corresponding axis. -/
theorem dominant_axis (η : W) (hη : ∀ α : C.fullCartan.h.root,
    C.fullCartan.rootBase.IsPos α →
    0 ≤ B₀ η ((C.fullCartan.rootSystem.root α).comp C.diagonalInclusion))
    (i : Fin n) : 0 ≤ B₀ (C.x i) η := by
  obtain ⟨α,ha⟩ := C.fullCoordinates.differences (.inr (.inl i)) (.inr (.inr i)) (by simp)
  have hp : C.fullCartan.rootBase.IsPos α := by
    apply (C.fullCartan.rootBase_isPos_iff α).mpr
    change 0 < (C.fullCartan.rootSystem.root α C.fullCartan.positiveElement).re
    rw [ha,LinearMap.sub_apply,Complex.sub_re,C.order_entry,C.order_entry]
    change 0 < planeOrder i - -planeOrder i
    linarith [planeOrder_pos i]
  have he : (C.fullCartan.rootSystem.root α).comp C.diagonalInclusion =
      C.x i + C.x i := by
    rw [ha]
    change (C.fullCoordinates.e (.inr (.inl i))).comp C.diagonalInclusion -
      (C.fullCoordinates.e (.inr (.inr i))).comp C.diagonalInclusion = _
    rw [C.restrict_coordinate,C.restrict_coordinate]
    exact sub_neg_eq_add _ _
  have h := hη α hp
  rw [he,map_add] at h
  rw [D.symmetric.eq]
  linarith

/-- The discarded part has nonpositive entries supported on the zero
coordinates of the projected point. -/
theorem projection_minimum (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (v : Fin n → ℝ) (η : W) (hη : ∀ i, 0 ≤ B₀ (C.x i) η) :
    let ν := weight C.q (v - fun _ ↦ 1)
    let ξ := weight C.q (shiftedRow v)
    B₀ (ν - ξ) (ν - ξ) ≤ B₀ (ν - η) (ν - η) := by
  dsimp only
  apply D.minimum_of_nonnegative_pairing
  rw [← map_sub, C.expand_weight, map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Pi.sub_apply,Pi.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,
    D.symmetric.eq (C.x i) (weight C.q (shiftedRow v)), C.axis_pair hD hn]
  rcases le_total (v i - 1) 0 with hi|hi
  · rw [show shiftedRow v i = 0 from max_eq_right hi,zero_mul,sub_zero,zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos hi (neg_nonpos.mpr (hη i))
  · rw [show shiftedRow v i = v i - 1 from max_eq_left hi,sub_self,zero_mul]


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
