import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Second order operators on real bilinear forms. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Infinitesimal action on the two arguments of a bilinear form. -/
def derivative (X : Module.End ℝ V) : Module.End ℝ (LinearMap.BilinForm ℝ V) where
  toFun B := LinearMap.comp B X + LinearMap.compl₂ B X
  map_add' B C := by
    ext x y
    change (B (X x) y + C (X x) y) + (B x (X y) + C x (X y)) =
      (B (X x) y + B x (X y)) + (C (X x) y + C x (X y))
    abel
  map_smul' t B := by
    ext x y
    exact (mul_add t (B (X x) y) (B x (X y))).symm

theorem derivative_apply (X : Module.End ℝ V) (B : LinearMap.BilinForm ℝ V) (x y : V) :
    derivative X B x y = B (X x) y + B x (X y) := rfl

/-- The square together with a real first order term. -/
def second (X : Module.End ℝ V) (a : ℝ) : Module.End ℝ (LinearMap.BilinForm ℝ V) :=
  (derivative X).comp (derivative X) + (2*a) • derivative X

theorem second_apply (X : Module.End ℝ V) (a : ℝ) (B : LinearMap.BilinForm ℝ V) (x : V) :
    second X a B x x = B (X (X x)) x + B x (X (X x)) + 2 * B (X x) (X x) +
      2*a*(B (X x) x + B x (X x)) := by
  change (derivative X (derivative X B) x x + 2*a*derivative X B x x) = _
  simp only [derivative_apply]
  ring

def square (u : Module.Dual ℝ V) : LinearMap.BilinForm ℝ V := u.smulRight u

theorem square_apply (u : Module.Dual ℝ V) (x y : V) :
    square u x y = u x * u y := rfl

variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

/-- Weighted sum of squares with drift. -/
def diffusion : Module.End ℝ (LinearMap.BilinForm ℝ V) := ∑ i, p i • second (A i) (l i)

theorem diffusion_apply (B : LinearMap.BilinForm ℝ V) (x y : V) :
    diffusion A p l B x y = ∑ i, p i * second (A i) (l i) B x y := by
  simp only [diffusion,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

def value (ν : ι → ℝ) : ℝ := ∑ i, p i * (4 * (ν i ^ 2 + l i * ν i))

theorem square_eigen (u : Module.Dual ℝ V) (μ : ι → ℝ)
    (hu : ∀ i x, u (A i x) = μ i * u x) :
    diffusion A p l (square u) = value p l μ • square u := by
  ext x y
  rw [diffusion_apply,value,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change p i * (derivative (A i) (derivative (A i) (square u)) x y +
    2*l i * derivative (A i) (square u) x y) = _
  simp only [derivative_apply,square_apply,hu]
  ring

end ClassicalFPP.PositiveResolvent
