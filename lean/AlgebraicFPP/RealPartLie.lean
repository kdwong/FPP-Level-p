import AlgebraicFPP.SphericalStabilizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback

/-! The inverse image of a complex Lie subalgebra in the given real form. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open scoped ComplexConjugate
variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  (S : LieSubalgebra ℂ (ℂ ⊗[ℝ] g))
local notation "σ" => complexificationConjugation g
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- The real Lie subalgebra cut out by a complex Lie subalgebra. -/
def realPart : LieSubalgebra ℝ g where
  carrier := {x | (1:ℂ) ⊗ₜ[ℝ] x ∈ S}
  zero_mem' := by
    change (1:ℂ) ⊗ₜ[ℝ] (0:g) ∈ S
    rw [TensorProduct.tmul_zero]
    exact S.zero_mem
  add_mem' {x y} hx hy := by
    change (1:ℂ) ⊗ₜ[ℝ] (x + y) ∈ S
    rw [TensorProduct.tmul_add]
    exact S.add_mem hx hy
  smul_mem' a x hx := by
    change (1:ℂ) ⊗ₜ[ℝ] (a • x) ∈ S
    rw [← TensorProduct.smul_tmul,Complex.real_smul,mul_one]
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      S.smul_mem (a:ℂ) (show (1:ℂ) ⊗ₜ[ℝ] x ∈ S from hx)
  lie_mem' {x y} hx hy := by
    change (1:ℂ) ⊗ₜ[ℝ] ⁅x,y⁆ ∈ S
    simpa only [LieAlgebra.ExtendScalars.bracket_tmul,mul_one] using
      S.lie_mem (show (1:ℂ) ⊗ₜ[ℝ] x ∈ S from hx) (show (1:ℂ) ⊗ₜ[ℝ] y ∈ S from hy)

local notation "f" => complexificationLieHom (LieSubalgebra.incl (realPart S))

theorem realPart_tmul (a : ℂ) (x : realPart S) :
    (f) (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] x.val := by
  change (realPart S).incl.toLinearMap.baseChange ℂ (a ⊗ₜ[ℝ] x) = _
  rw [LinearMap.baseChange_tmul]
  rfl

theorem realPart_image (u : ℂ ⊗[ℝ] realPart S) : (f) u ∈ S := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | tmul a x =>
    rw [realPart_tmul]
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      S.smul_mem a (show (1:ℂ) ⊗ₜ[ℝ] x.val ∈ S from x.property)

def realPartMap : (ℂ ⊗[ℝ] realPart S) →ₗ⁅ℂ⁆ S where
  toFun u := ⟨(f) u,realPart_image S u⟩
  map_add' x y := Subtype.ext (map_add (f) x y)
  map_smul' a x := Subtype.ext (map_smul (f) a x)
  map_lie' {x y} := Subtype.ext ((f).map_lie x y)

theorem realPartMap_injective : Function.Injective (realPartMap S) := by
  have h : Function.Injective (f) :=
    injective_complexification_of_injective (realPart S).incl.toLinearMap Subtype.val_injective
  exact fun _ _ e ↦ h (congrArg Subtype.val e)

theorem realPart_conjugate (u : ℂ ⊗[ℝ] realPart S) :
    (f) (complexificationConjugation (realPart S) u) = σ ((f) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rw [complexificationConjugation_tmul,realPart_tmul,realPart_tmul,
      complexificationConjugation_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

end ClassicalFPP.CompactFactor
