import AlgebraicFPP.AngularPairedSums
import AlgebraicFPP.QuaternionicCompactRho
import AlgebraicFPP.QuaternionicPositiveCartan
import AlgebraicFPP.TypeARootSum

/-! The restriction of the full half-sum for the quaternionic real form. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
open PairedSums
local notation "W" => Module.Dual ℂ D.h

def diagonalInclusion : D.h →ₗ[ℂ] C.fullCartan.h where
  toFun := C.embed
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_coordinate (j : J) :
    (C.fullCoordinates.e j).comp C.diagonalInclusion = signed C.x j := by
  ext T
  cases j with
  | inl i =>
    change (C.matrixRealization.coordinates 0).e (.inl i) (C.embed T) = weight C.q (axis i) T
    rw [C.coordinates_inl,C.axis_eval]
  | inr i =>
    change (C.matrixRealization.coordinates 0).e (.inr i) (C.embed T) = -(weight C.q (axis i) T)
    rw [C.coordinates_inr,C.axis_eval]

theorem order_entry (j : J) :
    (C.fullCoordinates.e j C.fullCartan.positiveElement).re =
      signed (fun i ↦ (C.q D.positiveElement i).re) j := by
  change (((C.fullCoordinates.e j).comp C.diagonalInclusion) D.positiveElement).re = _
  rw [C.restrict_coordinate]
  cases j with
  | inl i => exact congrArg Complex.re (C.axis_eval i D.positiveElement)
  | inr i =>
    change (-(weight C.q (axis i) D.positiveElement)).re = -(C.q D.positiveElement i).re
    rw [C.axis_eval,Complex.neg_re]

theorem full_sum :
    (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦ C.fullCartan.rootBase.IsPos a),
      (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
    (D.rho + D.rho - ∑ i, C.x i) + (D.rho + D.rho - ∑ i, C.x i) := by
  have he (i j : J) : (C.fullCoordinates.e i - C.fullCoordinates.e j).comp C.diagonalInclusion =
      signed C.x i - signed C.x j := by
    rw [← C.restrict_coordinate,← C.restrict_coordinate]
    rfl
  rw [C.fullCoordinates.sum_roots (fun z ↦ z.comp C.diagonalInclusion), C.compact_rho]
  simp only [C.order_entry,he]
  exact ordered_pairs C.order C.positive C.x

theorem restricted_rho :
    (1 / 2 : ℂ) • (∑ a ∈ Finset.univ.filter (fun a : C.fullCartan.h.root ↦
      True ∧ C.fullCartan.rootBase.IsPos a), (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) =
      D.rho + D.rho - ∑ i, C.x i := by
  simp only [true_and,C.full_sum]
  rw [← two_smul ℂ,smul_smul]
  norm_num

theorem sum_x : (∑ i, C.x i) = weight C.q (fun _ ↦ 1) := by
  ext T
  rw [LinearMap.sum_apply,weight_eval]
  simp [x,C.axis_eval]

theorem rho_row :
    D.rho = weight C.q (row (fun i ↦ n - i.val)) := by
  rw [C.compact_rho,triangle]
  ext T
  rw [LinearMap.sum_apply,weight_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply,nsmul_eq_mul]
  simp only [x,C.axis_eval,row,Complex.ofReal_natCast]

end Matrices
end TypeC
end ClassicalFPP.SectionNine
