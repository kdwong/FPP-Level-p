import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Projection

/-! The complementary subspace of a matrix parabolic determined by a real diagonal. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2650
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace NegativeMatrixEntries
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι g : Type} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (ρ : g ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ) (a : ι → ℝ)

abbrev Slot (a : ι → ℝ) := {u : ι × ι // a u.1 < a u.2}

/-- Retain the matrix entries of strictly negative degree. -/
def project : g →ₗ[ℂ] (Slot a → ℂ) where
  toFun x u := ρ x u.val.1 u.val.2
  map_add' x y := by ext; rw [map_add]; rfl
  map_smul' t x := by ext; rw [map_smul]; rfl

/-- Extend the negative entries by zero elsewhere. -/
def insert : (Slot a → ℂ) →ₗ[ℂ] g where
  toFun x := ρ.symm (Matrix.of fun i j ↦ if h : a i < a j then x ⟨(i,j),h⟩ else 0)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply]
    split <;> simp
  map_smul' t x := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply,Matrix.of_apply]
    split <;> simp

theorem insert_apply (x : Slot a → ℂ) (i j : ι) :
    ρ (insert ρ a x) i j = if h : a i < a j then x ⟨(i,j),h⟩ else 0 := by
  simp only [insert,LinearMap.coe_mk,AddHom.coe_mk,LieEquiv.apply_symm_apply,Matrix.of_apply]

theorem left : Function.LeftInverse (project ρ a) (insert ρ a) := by
  intro x
  funext u
  change ρ (insert ρ a x) u.val.1 u.val.2 = x u
  rw [insert_apply,dif_pos u.property]

theorem complementary (p : Submodule ℂ g)
    (hp : ∀ x, x ∈ p ↔ ∀ i j, a i < a j → ρ x i j = 0) :
    IsCompl (insert ρ a).range p := by
  let E := LinearEquiv.ofInjective (insert ρ a) (left ρ a).injective
  let f := E.toLinearMap.comp (project ρ a)
  have hf : ∀ x : (insert ρ a).range, f x = x := by
    rintro ⟨x,y,rfl⟩
    change E (project ρ a (insert ρ a y)) = _
    rw [left ρ a y]
    rfl
  have he : f.ker = p := by
    ext x
    rw [LinearMap.mem_ker,hp]
    change E (project ρ a x) = 0 ↔ _
    rw [map_eq_zero_iff _ E.injective]
    exact ⟨fun h i j hij ↦ congrFun h ⟨(i,j),hij⟩,fun h ↦ funext fun u ↦ h _ _ u.property⟩
  exact he ▸ LinearMap.isCompl_of_proj hf

end NegativeMatrixEntries

end ClassicalFPP
