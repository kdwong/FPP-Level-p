import ClassicalFPP.IsotypicFormPositivity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The invariant product on the compact space of the infinitesimal action. -/

noncomputable section

open Representation Module
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

/-- The sesquilinear tensor product, conjugate linear in the first argument. -/
def productForm : (M ⊗[ℂ] V) →ₗ⋆[ℂ] (M ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
  (TensorProduct.dualDistrib ℂ M V).comp (TensorProduct.map B H)

@[simp] theorem productForm_tmul (x y : M) (v w : V) :
    productForm B H (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w) = B x y * H v w := by
  rw [productForm, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply]

theorem productForm_positive [FiniteDimensional ℂ V]
    (hs : H.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (hb : ∀ v, v ≠ 0 → 0 < (B v v).re) (d : M ⊗[ℂ] V) (hd : d ≠ 0) :
    0 < (productForm B H d d).re := by
  exact positive_on_tensorEvaluation_range H B (productForm B H) LinearMap.id 1
    (fun _ _ _ _ ↦ by simp) hs hp (by decide) hb d ⟨d, rfl⟩ hd

theorem productForm_invariant {K : Type*} [Group K] (ρ : Representation ℂ K M)
    (σ : Representation ℂ K V)
    (hb : ∀ k x y, B (ρ k x) (ρ k y) = B x y)
    (hh : ∀ k x y, H (σ k x) (σ k y) = H x y)
    (k : K) (x y : M ⊗[ℂ] V) :
    productForm B H (ρ.tprod σ k x) (ρ.tprod σ k y) = productForm B H x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul x v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul y w => simp only [Representation.tprod_apply, TensorProduct.map_tmul, productForm_tmul, hb, hh]

/-- The adjoint of a product functional at the identity. The first
functional has support on a family of independent axes. -/
theorem productForm_adjoint {ι : Type*} [Fintype ι]
    (a : ι → M) (w : V) (b : ι → ℂ)
    (ζ : Dual ℂ M) (f : Dual ℂ V)
    (ha : ∀ x, ζ x = ∑ i, conj (b i) * B (a i) x)
    (hw : ∀ v, f v = H w v) (d : M ⊗[ℂ] V) :
    TensorProduct.dualDistrib ℂ M V (ζ ⊗ₜ[ℂ] f) d =
      productForm B H (∑ i, b i • (a i ⊗ₜ[ℂ] w)) d := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add d d' hd hd' => simp only [map_add, hd, hd']
  | tmul x v =>
    simp only [TensorProduct.dualDistrib_apply, ha, hw, Finset.sum_mul, map_sum,
      LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      productForm_tmul, mul_assoc]

end ClassicalFPP.SectionSix
