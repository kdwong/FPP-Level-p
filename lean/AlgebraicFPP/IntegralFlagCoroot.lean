import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualCoroot
import AlgebraicFPP.IntegralFlagParameter

/-! Restricted coroots with scalar coordinates on lines and planes. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable {R : IntegralDatum} {F : SplitMatrices P R.blockNumber J}
local notation "Idx" => Fin R.blockNumber
variable (R)

def width (i : Idx) : ℝ := (R.blockDimension i).re

theorem width_pos (i : Idx) : 0 < width R i := by
  obtain ⟨i|a,rfl⟩ := R.slot.surjective i <;> simp only [width,IntegralDatum.line_dimension,IntegralDatum.plane_dimension] <;> norm_num

theorem width_cast (i : Idx) : (width R i : ℂ) = R.blockDimension i := by
  obtain ⟨i|a,rfl⟩ := R.slot.surjective i <;> simp only [width,IntegralDatum.line_dimension,IntegralDatum.plane_dimension] <;> norm_num

def weightedNorm (β : (Idx → ℝ) → ℝ) : ℝ :=
  ∑ i, vectorOf β i * vectorOf β i / width R i

def blockCoroot (β : (Idx → ℝ) → ℝ) (i : Idx) : ℝ :=
  (2 / weightedNorm R β) * (vectorOf β i / width R i)

variable {R} {β : (Fin R.blockNumber → ℝ) → ℝ}

theorem Joint.weighted_positive (h : F.Joint β) {w : Idx → ℝ} (hw : 0 < β w) :
    0 < weightedNorm R β := by
  obtain ⟨i,hi⟩ : ∃ i, vectorOf β i ≠ 0 := by
    by_contra! hz
    rw [← h.evaluate w] at hw
    simp [hz] at hw
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (mul_self_nonneg _) (width_pos R i).le)
    ⟨i,Finset.mem_univ _,div_pos (mul_self_pos.mpr hi) (width_pos R i)⟩

theorem Joint.blockCoroot_apply (h : F.Joint β) {w : Idx → ℝ} (hw : 0 < β w) :
    β (blockCoroot R β) = 2 := by
  rw [← h.evaluate]
  simp only [blockCoroot,mul_assoc,← Finset.mul_sum]
  simp only [div_mul_eq_mul_div (vectorOf β _) (width R _) (vectorOf β _)]
  exact div_mul_cancel₀ _ (h.weighted_positive hw).ne'

theorem Joint.determinant_coroot (h : F.Joint β) (z : Idx → ℝ) :
    R.determinantParameter z (fun i ↦ (blockCoroot R β i : ℂ)) =
      (((2 / weightedNorm R β) * β z : ℝ) : ℂ) := by
  rw [← h.evaluate z,Finset.mul_sum]
  simp only [IntegralDatum.determinantParameter,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [blockCoroot,← width_cast]
  have hp := width_pos R i
  norm_cast
  field_simp

#print axioms Joint.blockCoroot_apply
#print axioms Joint.determinant_coroot
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
