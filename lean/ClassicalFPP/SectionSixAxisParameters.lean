import ClassicalFPP.SectionSixCartanSigns

/-! The normalized split character in the residual orthogonal frame. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
open scoped ComplexConjugate
namespace IntegralDatum

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  {R : IntegralDatum} {I : Finset (Fin R.f)}

/-- One scalar coordinate per line and one scalar coordinate for
the centre of each two-dimensional plane. -/
abbrev SplitCoordinates (R : IntegralDatum) (a : Type) [AddCommGroup a] [Module ℂ a] :=
  a ≃ₗ[ℂ] ((Fin R.f ⊕ Fin R.r) → ℂ)

variable (E : R.SplitCoordinates a)

/-- The determinant on a two-dimensional scalar block contributes
twice the logarithmic scalar coordinate. -/
def parameterAt (R : IntegralDatum) (E : R.SplitCoordinates a)
    (x : Fin R.f → ℝ) : Dual ℂ a :=
  (∑ i, (x i : ℂ) • (LinearMap.proj (.inl i)).comp E.toLinearMap) +
  ∑ j, (2 * (R.y j : ℂ)) • (LinearMap.proj (.inr j)).comp E.toLinearMap

def lineDirection (R : IntegralDatum) (E : R.SplitCoordinates a)
    (I : Finset (Fin R.f)) : Dual ℂ a :=
  ∑ i ∈ I, (LinearMap.proj (.inl i)).comp E.toLinearMap

theorem parameterAt_apply (x : Fin R.f → ℝ) (H : a) :
    R.parameterAt E x H =
      (∑ i, (x i : ℂ) * E H (.inl i)) + ∑ j, 2 * (R.y j : ℂ) * E H (.inr j) := by
  simp only [parameterAt, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.proj_apply]

theorem lineDirection_apply (I : Finset (Fin R.f)) (H : a) :
    R.lineDirection E I H = ∑ i ∈ I, E H (.inl i) := by
  simp only [lineDirection, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.proj_apply]

theorem parameterAt_lineAt (I : Finset (Fin R.f)) (t : ℝ) :
    R.parameterAt E (R.lineAt I t) = R.parameterAt E R.x + (t : ℂ) • R.lineDirection E I := by
  apply LinearMap.ext
  intro H
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    parameterAt_apply, parameterAt_apply, lineDirection_apply, Finset.mul_sum]
  simp only [lineAt, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- A correcting reflection fixes the two functionals separately,
since it fixes the complete real ray. -/
theorem CartanSigns.fix_characters (s : R.CartanSigns I) (H H' : a)
    (hl : ∀ i, E H' (.inl i) =
      (s.reflection (.inl (R.realAxis i)) : ℂ) * E H (.inl i))
    (hp : ∀ j, E H' (.inr j) = E H (.inr j)) :
    R.parameterAt E R.x H' = R.parameterAt E R.x H ∧
      R.lineDirection E I H' = R.lineDirection E I H := by
  have h (t : ℝ) :
      R.parameterAt E (R.lineAt I t) H' = R.parameterAt E (R.lineAt I t) H := by
    rw [parameterAt_apply, parameterAt_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he := congrArg (fun X ↦ X (.inl (R.realAxis i)) (R.realAxis i)) (s.fixes t)
      have hs : s.reflection (.inl (R.realAxis i)) * R.lineAt I t i = R.lineAt I t i := by
        simpa [Matrix.diagonal_mul, splitMatrix, splitAxes, realAxis] using he
      rw [hl, ← mul_assoc, mul_comm _ (s.reflection _ : ℂ), ← Complex.ofReal_mul, hs]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hp]
  have h₀ : R.parameterAt E R.x H' = R.parameterAt E R.x H := by
    simpa [parameterAt_lineAt] using h 0
  exact ⟨h₀, add_left_cancel (a := R.parameterAt E R.x H)
    (by simpa [parameterAt_lineAt, h₀] using h 1)⟩

end IntegralDatum
end ClassicalFPP.SectionSix
