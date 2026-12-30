import AlgebraicFPP.Variation
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Differentiating rational group actions along a curve of algebraic points. -/
noncomputable section
open TauCeti.Comodule Module
open scoped TensorProduct
namespace ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B V)

theorem coefficient_component (f : B →ₗ[ℂ] ℂ) (l : Dual ℂ V) (v : V) :
    letI := c
    f (matrixCoefficient (C := B) l v) = l (coactComponent f v) := by
  letI := c
  rw [matrixCoefficient_def]
  change f (TensorProduct.lid ℂ B (TensorProduct.map l LinearMap.id (c.coact v))) =
    l (LinearMap.tensorComponent f (c.coact v))
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u b => simp [LinearMap.tensorComponent_tmul,mul_comm]

theorem atPoint_derivative (p : ℝ → B →ₐ[ℂ] ℂ) (D : AlgebraicGroupLieAlgebra ℂ B)
    (hp : ∀ a, HasDerivAt (fun t ↦ p t a) (tangentFunctional B D a) 0) (v : V) :
    letI := c
    Variation.Derivative (fun t ↦ atPoint (p t) c v) (coactComponent (tangentFunctional B D) v) := by
  letI := c
  intro l
  have he (t : ℝ) : p t (matrixCoefficient (C := B) l v) = l (atPoint (p t) c v) :=
    coefficient_component c (p t).toLinearMap l v
  have h := hp (matrixCoefficient (C := B) l v)
  simp only [he,coefficient_component c (tangentFunctional B D)] at h
  exact h

theorem continuous_atPoint_coefficient {J : Type*} [TopologicalSpace J]
    (p : J → B →ₐ[ℂ] ℂ) (hp : ∀ a, Continuous (fun t ↦ p t a)) (v : V) (l : Dual ℂ V) :
    Continuous (fun t ↦ l (atPoint (p t) c v)) := by
  letI := c
  refine (hp (matrixCoefficient (C := B) l v)).congr fun t ↦ ?_
  exact coefficient_component c (p t).toLinearMap l v

end ClassicalFPP.RationalComodule
