import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagKilling
import AlgebraicFPP.IntegralFlagGrouping
import AlgebraicFPP.IntegralFlagNumbering

/-! Orthogonality and squared lengths for the simultaneous real splitting. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable {R : IntegralDatum} (F : SplitMatrices P R.c J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)

theorem group_orthogonal {s c : ℕ} (G₁ : SplitMatrices P c J) (p : Fin c → Fin s)
    (hp : ∀ i j, i ≠ j → κ (G₁.axis i) (G₁.axis j) = 0)
    (i j : Fin s) (ne : i ≠ j) :
    κ ((G₁.grouped p).axis i) ((G₁.grouped p).axis j) = 0 := by
  rw [grouped_axis, grouped_axis, map_sum (κ), LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro y _
  split
  · next hx =>
      split
      · next hy => exact hp x y (fun h ↦ ne (hx.symm.trans ((congrArg p h).trans hy)))
      · exact map_zero _
  · rw [map_zero]; rfl

local notation "B" => F.grouped R.blockAt

theorem real_axis (i : Fin R.f) :
    (B).axis (R.slot (.inl i)) = F.axis (R.realNumbering (R.realAxis i)) :=
  (F.grouped_axis _ _).trans (R.line_sum F.axis i)

theorem paired_axis (i : Fin R.r) :
    (B).axis (R.slot (.inr i)) =
      F.axis (R.realNumbering (R.plusAxis i)) + F.axis (R.realNumbering (R.minusAxis i)) :=
  (F.grouped_axis _ _).trans (R.plane_sum F.axis i)

include ho hn in
theorem group_norm (i : Fin R.blockNumber) :
    κ ((B).axis i) ((B).axis i) = n * R.blockDimension i := by
  obtain ⟨i|a,rfl⟩ := R.slot.surjective i
  · rw [real_axis,hn,R.line_dimension,mul_one]
  · have hd : R.realNumbering (R.plusAxis a) ≠ R.realNumbering (R.minusAxis a) := by
      apply R.realNumbering.injective.ne
      exact fun h ↦ Sum.inl_ne_inr (Sum.inl.inj h)
    rw [paired_axis, map_add (κ), LinearMap.add_apply, map_add, map_add, hn, hn, ho _ _ hd,
      ho _ _ hd.symm, R.plane_dimension,add_zero,zero_add,mul_two]

include ho hn in
theorem group_axis_ne_zero (nn : n ≠ 0) (i : Fin R.blockNumber) : (B).axis i ≠ 0 := by
  intro he
  have h := F.group_norm (R := R) ho hn i
  rw [he,map_zero (κ)] at h
  exact mul_ne_zero nn (R.blockDimension_ne_zero i) h.symm

#print axioms group_orthogonal
#print axioms group_norm
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
