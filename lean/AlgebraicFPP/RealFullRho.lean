import AlgebraicFPP.RealCompactRho
import AlgebraicFPP.OrthogonalOrderedPairs
import AlgebraicFPP.TypeARootSum

/-! The two shifts on the real special linear Cartan subtract one
from every compact coordinate, for either parity of the dimension. -/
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

open PairedSums

def diagonalInclusion : D.h →ₗ[ℂ] C.fullCartan.h where
  toFun := C.embed
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


theorem restrict_coordinate (j : J) :
    (C.fullCoordinates.e j).comp C.diagonalInclusion = withZeros odd.toNat C.x j := by
  ext T
  change (C.matrixRealization.coordinates 0).e j (C.embed T) = _
  rw [C.entry_embed]
  rcases j with i|i|i <;> simp [entries,withZeros,signed,x,C.axis_eval]

theorem order_entry (j : J) :
    (C.fullCoordinates.e j C.fullCartan.positiveElement).re =
      withZeros odd.toNat planeOrder j := C.regular_entry 0 j

theorem full_sum :
    (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦ C.fullCartan.rootBase.IsPos a),
      (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
      (D.rho + D.rho + ∑ i, C.x i) + (D.rho + D.rho + ∑ i, C.x i) := by
  have he (i j : J) : (C.fullCoordinates.e i - C.fullCoordinates.e j).comp C.diagonalInclusion =
      withZeros odd.toNat C.x i - withZeros odd.toNat C.x j := by
    rw [← C.restrict_coordinate,← C.restrict_coordinate]
    rfl
  rw [C.fullCoordinates.sum_roots (fun z ↦ z.comp C.diagonalInclusion), C.compact_rho]
  simp only [C.order_entry,he]
  rw [ordered_withZeros planeOrder_anti planeOrder_pos]
  abel

theorem restricted_rho :
    (1 / 2 : ℂ) • (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦
      True ∧ C.fullCartan.rootBase.IsPos a), (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
      D.rho + D.rho + ∑ i, C.x i := by
  simp only [true_and,C.full_sum]
  rw [← two_smul ℂ,smul_smul]
  norm_num

theorem sum_x : (∑ i, C.x i) = weight C.q (fun _ ↦ 1) := by
  ext T
  rw [LinearMap.sum_apply,weight_eval]
  simp [x,C.axis_eval]


theorem triangle_row : triangle C.x = weight C.q planeOrder := by
  unfold triangle
  ext T
  rw [LinearMap.sum_apply,weight_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply,nsmul_eq_mul]
  simp only [x,C.axis_eval,planeOrder,Complex.ofReal_natCast]

def compactShift (odd : Bool) (i : Fin n) : ℝ :=
  2 * planeOrder i - 2 + odd.toNat

theorem compact_shift : 2 • D.rho = weight C.q (compactShift odd) := by
  have he : compactShift (n := n) odd =
      (planeOrder + planeOrder) - ((fun _ ↦ 1) + (fun _ ↦ 1)) + odd.toNat • (fun _ ↦ 1) := by
    funext i
    simp [compactShift,two_mul]
    norm_num
  rw [two_smul ℕ,C.compact_rho,he,map_add,map_sub,map_add,map_add,map_nsmul,
    C.triangle_row,C.sum_x]

theorem parameter_shift (w : Fin n → ℝ) :
    weight C.q w + 2 • D.rho -
      (1 / 2 : ℂ) • (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦
        True ∧ C.fullCartan.rootBase.IsPos a),
          (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
      weight C.q (w - fun _ ↦ 1) := by
  rw [C.restricted_rho,C.sum_x,map_sub,two_smul ℕ]
  abel


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
