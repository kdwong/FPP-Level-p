import AlgebraicFPP.Variation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The product rule for curves specified by their linear functionals. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.Variation

variable {V W Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]


theorem Derivative.reverse {f : ℝ → V} {x : V} (h : Derivative f x) :
    Derivative (fun t ↦ f (-t)) (-x) := by
  intro l
  have hh : HasDerivAt (fun t ↦ l (f t)) (l x) ((0 : ℝ) - 0) := by simpa using h l
  simpa using hh.comp_const_sub 0 0

theorem Derivative.linear {f : ℝ → V} {x : V} (h : Derivative f x) (l : V →ₗ[ℂ] W) :
    Derivative (fun t ↦ l (f t)) (l x) := fun z ↦ h (z.comp l)

theorem Derivative.apply [FiniteDimensional ℂ V]
    {A : ℝ → V →ₗ[ℂ] W} {T : V →ₗ[ℂ] W} {f : ℝ → V} {x : V}
    (hf : Derivative f x) (ha : ∀ v, Derivative (fun t ↦ A t v) (T v)) :
    Derivative (fun t ↦ A t (f t)) (A 0 x + T (f 0)) := by
  intro l
  let b := finBasis ℂ V
  have h (S : V →ₗ[ℂ] W) (v : V) :
      l (S v) = ∑ i, b.coord i v * l (S (b i)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
  rw [map_add,h (A 0) x,h T (f 0),← Finset.sum_add_distrib]
  simp_rw [show (fun t ↦ l (A t (f t))) =
    fun t ↦ ∑ i, b.coord i (f t) * l (A t (b i)) from funext fun t ↦ h _ _]
  exact HasDerivAt.fun_sum fun i _ ↦ (hf (b.coord i)).mul (ha (b i) l)

theorem Derivative.tensor [FiniteDimensional ℂ V]
    {f : ℝ → V} {g : ℝ → W} {x : V} {y : W} (hf : Derivative f x) (hg : Derivative g y) :
    Derivative (fun t ↦ f t ⊗ₜ[ℂ] g t) (x ⊗ₜ[ℂ] g 0 + f 0 ⊗ₜ[ℂ] y) := by
  let B := TensorProduct.mk ℂ V W
  exact hf.apply (A := fun t ↦ B.flip (g t)) (T := B.flip y)
    (fun v ↦ hg.linear (B v))

end ClassicalFPP.Variation
