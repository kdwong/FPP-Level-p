import AlgebraicFPP.RealOrthogonalAxes
import AlgebraicFPP.RealCoordinateForms
import AlgebraicFPP.RealFullRho

/-! The restriction of the dual Killing form is a positive scalar
multiple of the ordinary real dot product on the plane coordinates. -/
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

theorem axis_pair (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (v : Fin n → ℝ) (i : Fin n) :
    B₀ (weight C.q v) (C.x i) = v i * B₀ (C.x i) (C.x i) := by
  rw [C.expand_weight,map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  · intro j _ hj
    rw [map_smul,LinearMap.smul_apply,C.axes_orthogonal hD hn hj,smul_zero]
  · simp

theorem dot_product (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (v w : Fin n → ℝ) (k : Fin n) :
    B₀ (weight C.q v) (weight C.q w) = (v ⬝ᵥ w) * B₀ (C.x k) (C.x k) := by
  rw [C.expand_weight w,map_sum,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,C.axis_pair hD hn,C.axes_eq i k]
  ring

theorem plane_pair (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (v : Fin n → ℝ) (k : Fin n) (i : J) :
    B₀ (weight C.q v) (PairedSums.withZeros odd.toNat C.x i) =
      planeEntries v i * B₀ (C.x k) (C.x k) := by
  rcases i with i|i|i
  · simp [planeEntries,PairedSums.withZeros]
  · change B₀ (weight C.q v) (C.x i) = v i * _
    rw [C.axis_pair hD hn,C.axes_eq i k]
  · change B₀ (weight C.q v) (-C.x i) = -v i * _
    rw [map_neg,C.axis_pair hD hn,C.axes_eq i k,neg_mul]

theorem pairing_iff (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (k : Fin n) (v : Fin n → ℝ) (a : C.fullCartan.h.root) (i j : J)
    (hr : C.fullCartan.rootSystem.root a = C.fullCoordinates.e i - C.fullCoordinates.e j) :
    0 ≤ B₀ (weight C.q v) ((C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) ↔
      planeEntries v j ≤ planeEntries v i := by
  have he : (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion =
      PairedSums.withZeros odd.toNat C.x i - PairedSums.withZeros odd.toNat C.x j := by
    rw [hr,← C.restrict_coordinate,← C.restrict_coordinate]
    rfl
  rw [he,map_sub,C.plane_pair hD hn v k i,C.plane_pair hD hn v k j,← sub_mul]
  exact (mul_nonneg_iff_of_pos_right (C.axis_pos k)).trans sub_nonneg


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
