import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagNumbering
import ClassicalFPP.SectionSixSmallRotations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A real orthonormal basis adapted to the prescribed isotropic directions. -/
noncomputable section
open Module Complex
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option Elab.async false

namespace ClassicalFPP.SectionSix.IntegralDatum
variable (R : IntegralDatum)
local notation "e" => Pi.basisFun ℂ R.Axis

def euclidean : R.Axis → R.SmallSpace
  | .inl (.inl i) => (1/2:ℂ) • (e) (R.plusAxis i) + (e) (R.minusAxis i)
  | .inl (.inr i) => (-I/2:ℂ) • (e) (R.plusAxis i) + I • (e) (R.minusAxis i)
  | .inr i => R.realVector i

theorem euclidean_form (x y : R.Axis) :
    R.smallForm (R.euclidean x) (R.euclidean y) = if x = y then 1 else 0 := by
  have hp (i) : R.plusAxis i = Sum.inl (Sum.inl i) := rfl
  have hm (i) : R.minusAxis i = Sum.inl (Sum.inr i) := rfl
  have hr (i) : R.realAxis i = Sum.inr i := rfl
  rcases x with (i|i)|i <;> rcases y with (j|j)|j <;>
    simp only [euclidean,realVector,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,smallForm_pair] <;>
    simp [hp,hm,hr,dualAxis] <;>
    split_ifs <;> first | ring1 | linear_combination -I_sq

theorem euclidean_pos (i : Fin R.r) :
    R.euclidean (R.plusAxis i) + I • R.euclidean (R.minusAxis i) = R.isotropicBasis i := by
  change ((1/2:ℂ) • (e) (R.plusAxis i) + (e) (R.minusAxis i)) +
    I • ((-I/2:ℂ) • (e) (R.plusAxis i) + I • (e) (R.minusAxis i)) = (e) (R.plusAxis i)
  rw [smul_add,smul_smul,smul_smul,show I * (-I/2) = 1/2 by rw [← mul_div_assoc,mul_neg,I_mul_I,neg_neg],
    I_mul_I,neg_one_smul]
  module

theorem euclidean_neg (i : Fin R.r) :
    R.euclidean (R.plusAxis i) - I • R.euclidean (R.minusAxis i) =
      (2:ℂ) • (e) (R.minusAxis i) := by
  have he := R.euclidean_pos i
  have hp : R.euclidean (R.plusAxis i) =
      (1/2:ℂ) • R.isotropicBasis i + (e) (R.minusAxis i) := rfl
  linear_combination (norm := module) (2:ℂ) • hp - he

theorem euclidean_spans :
    ⊤ ≤ Submodule.span ℂ (Set.range R.euclidean) := by
  let W := Submodule.span ℂ (Set.range R.euclidean)
  have hs (i) : R.euclidean i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  rw [← (e).span_eq,Submodule.span_le]
  rintro _ ⟨(i|i)|i,rfl⟩
  · change R.isotropicBasis i ∈ W
    rw [← R.euclidean_pos]
    exact W.add_mem (hs _) (W.smul_mem _ (hs _))
  · apply (W.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
    change (2:ℂ) • (e) (R.minusAxis i) ∈ W
    rw [← R.euclidean_neg]
    exact W.sub_mem (hs _) (W.smul_mem _ (hs _))
  exact hs (R.realAxis i)

def euclideanBasis : Basis R.Axis ℂ R.SmallSpace :=
  basisOfTopLeSpanOfCardEqFinrank R.euclidean R.euclidean_spans (finrank_pi ℂ).symm

@[simp] theorem euclideanBasis_apply (i : R.Axis) :
    R.euclideanBasis i = R.euclidean i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ R.euclidean_spans _) i

#print axioms euclideanBasis
end ClassicalFPP.SectionSix.IntegralDatum
