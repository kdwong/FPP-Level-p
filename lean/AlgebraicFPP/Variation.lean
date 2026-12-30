import SharedGK.Modules.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! First and second variation of a bilinear pairing along a group orbit.
Only derivatives at the identity are required. -/

noncomputable section
open Filter Module
open scoped Topology
namespace ClassicalFPP.Variation
set_option autoImplicit false

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The derivative is specified by all linear functionals. -/
def Derivative (f : ℝ → V) (x : V) : Prop :=
  ∀ a : Dual ℂ V, HasDerivAt (fun t ↦ a (f t)) (a x) 0

theorem first {f : ℝ → V} {x : V} (hf : Derivative f x) (a : Dual ℂ V)
    (hm : ∀ t, (a (f t)).re ≤ (a (f 0)).re) : (a x).re = 0 := by
  have h : IsLocalMax (fun t ↦ (a (f t)).re) 0 := Eventually.of_forall hm
  exact h.hasDerivAt_eq_zero (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hf a))

private def quotient (f : ℝ → V) (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (f t - f 0)

theorem Derivative.limit {f : ℝ → V} {x : V} (h : Derivative f x) (a : Dual ℂ V) :
    Tendsto (fun t ↦ a (quotient f t)) (𝓝[≠] 0) (𝓝 (a x)) := by
  simpa only [quotient,map_smul,map_sub,zero_add,Complex.real_smul,smul_eq_mul] using
    (h a).tendsto_slope_zero

variable [FiniteDimensional ℂ V]

private theorem pairing {f g : ℝ → V} {x y : V} (hf : Derivative f x)
    (hg : Derivative g y) (B : LinearMap.BilinForm ℂ V) :
    Tendsto (fun t ↦ B (quotient f t) (quotient g t)) (𝓝[≠] 0) (𝓝 (B x y)) := by
  let b := finBasis ℂ V
  have he (v w : V) : B v w = ∑ i, b.coord i v * B (b i) w := by
    calc
      B v w = B (∑ i, b.repr v i • b i) w := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        smul_eq_mul,Basis.coord_apply]
  have e : (fun t ↦ B (quotient f t) (quotient g t)) =
      (fun t ↦ ∑ i, b.coord i (quotient f t) * B (b i) (quotient g t)) := funext fun t ↦ he _ _
  rw [e, he x y]
  exact tendsto_finsetSum _ fun i _ ↦ (hf.limit (b.coord i)).mul (hg.limit (B (b i)))

/-- Dividing the two displacements by the same real parameter preserves
the sign of the real part of their pairing. -/
theorem second {f g : ℝ → V} {x y : V} (hf : Derivative f x) (hg : Derivative g y)
    (B : LinearMap.BilinForm ℂ V)
    (hm : ∀ t, 0 ≤ (B (f t - f 0) (g t - g 0)).re) :
    0 ≤ (B x y).re := by
  have h := (Complex.continuous_re.tendsto (B x y)).comp (pairing hf hg B)
  apply ge_of_tendsto h
  refine Eventually.of_forall fun t ↦ ?_
  simp only [Function.comp_apply,quotient,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (hm t)

/-- The two inequalities follow by applying maximality to a group
element and to its inverse, respectively. -/
theorem second_of_maximal {f g : ℝ → V} {x y : V}
    (hf : Derivative f x) (hg : Derivative g y) (B : LinearMap.BilinForm ℂ V)
    (he : ∀ t, B (f t) (g t) = B (f 0) (g 0))
    (hl : ∀ t, (B (f t) (g 0)).re ≤ (B (f 0) (g 0)).re)
    (hr : ∀ t, (B (f 0) (g t)).re ≤ (B (f 0) (g 0)).re) :
    0 ≤ (B x y).re := by
  apply second hf hg B
  intro t
  rw [map_sub B, LinearMap.sub_apply, map_sub, map_sub, he]
  simp only [Complex.sub_re]
  exact sub_nonneg.mpr (le_trans (sub_nonpos.mpr (hr t)) (sub_nonneg.mpr (hl t)))

end ClassicalFPP.Variation
