import AlgebraicFPP.QuaternionicFullRho
import AlgebraicFPP.QuaternionicMetric

/-! Signs of restricted roots on quaternionic compact parameters. -/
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
local notation "B₀" => D.weightForm

theorem signed_pair (v : Fin n → ℝ) (k : Fin n) (i : J) :
    B₀ (weight C.q v) (signed C.x i) = signed v i * B₀ (C.x k) (C.x k) := by
  cases i with
  | inl i =>
    change B₀ (weight C.q v) (C.x i) = v i * _
    rw [C.axis_pair,C.axes_eq i k]
  | inr i =>
    change B₀ (weight C.q v) (-C.x i) = -v i * _
    rw [map_neg,C.axis_pair,C.axes_eq i k,neg_mul]

theorem pairing_iff (v : Fin n → ℝ) (a : C.fullCartan.h.root) (i j : J)
    (hr : C.fullCartan.rootSystem.root a = C.fullCoordinates.e i - C.fullCoordinates.e j) :
    0 ≤ B₀ (weight C.q v) ((C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) ↔
      signed v j ≤ signed v i := by
  let k := Sum.elim id id i
  have he : (C.fullCartan.rootSystem.root a).comp C.diagonalInclusion =
      signed C.x i - signed C.x j := by
    rw [hr,← C.restrict_coordinate,← C.restrict_coordinate]
    rfl
  rw [he,map_sub,C.signed_pair v k i,C.signed_pair v k j,← sub_mul]
  exact (mul_nonneg_iff_of_pos_right (C.axis_pos k)).trans sub_nonneg

theorem nonnegative_restriction {v : Fin n → ℝ} (hv : Antitone v) (hp : ∀ i, 0 ≤ v i)
    (a : C.fullCartan.h.root) (ha : C.fullCartan.rootBase.IsPos a) :
    0 ≤ B₀ (weight C.q v) ((C.fullCartan.rootSystem.root a).comp C.diagonalInclusion) := by
  obtain ⟨i,j,_,hr⟩ := C.fullCoordinates.roots a
  rw [C.pairing_iff v a i j hr]
  have h := (C.fullCartan.rootBase_isPos_iff a).mp ha
  change 0 < (C.fullCartan.rootSystem.root a C.fullCartan.positiveElement).re at h
  rw [hr,LinearMap.sub_apply,Complex.sub_re,sub_pos,C.order_entry,C.order_entry] at h
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [signed,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply] at h ⊢
  · exact hv (C.order.lt_iff_gt.mp h).le
  · exact (neg_nonpos.mpr (hp j)).trans (hp i)
  · exact False.elim ((C.positive j).not_ge (h.le.trans (neg_nonpos.mpr (C.positive i).le)))
  · rw [neg_le_neg_iff]
    exact hv (C.order.lt_iff_gt.mp (neg_lt_neg_iff.mp h)).le

end Matrices
end TypeC
end ClassicalFPP.SectionNine
