import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneKillingSymmetry

/-! Orthogonality of disjoint real split lines for the ambient Killing form. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  {D : Matrix J J ℂ} (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D)
local notation "κ" => killingForm ℂ g

theorem sign_action (ε : J → ℂ) (i j : J) :
    diagonal ε * symmetricUnit i j * diagonal ε =
      (ε i * ε j) • symmetricUnit i j := by
  ext k l
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  simp only [symmetricUnit,Matrix.add_apply,Matrix.single_apply]
  split_ifs with h₁ h₂ h₂
  · rcases h₁ with ⟨rfl,rfl⟩
    ring
  · rcases h₁ with ⟨rfl,rfl⟩
    ring
  · rcases h₂ with ⟨rfl,rfl⟩
    ring
  ring

theorem perpendicular {c : J → ℂ} (hd : D = diagonal c)
    {i j k l : J} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    {x y : g} (hx : (φ x).val = symmetricUnit i j)
    (hy : (φ y).val = symmetricUnit k l) : κ x y = 0 := by
  let ε : J → ℂ := fun p ↦ if p = i then -1 else 1
  have h : diagonal ε * diagonal ε = 1 := by
    rw [diagonal_mul_diagonal]
    have hs : (fun j ↦ ε j * ε j) = fun _ : J ↦ (1:ℂ) := by
      funext j
      unfold ε
      split <;> simp
    rw [hs,diagonal_one]
  have hh : (diagonal ε).transpose * D * diagonal ε = D := by
    rw [hd,diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext p
    simp only [ε]
    split <;> ring
  have h₁ : diagonal ε * (φ x).val * diagonal ε = (φ (-x)).val := by
    rw [map_neg]
    change _ = -(φ x).val
    rw [hx,sign_action]
    simp [ε,Ne.symm hij]
  have h₂ : diagonal ε * (φ y).val * diagonal ε = (φ y).val := by
    rw [hy,sign_action]
    simp [ε,Ne.symm hik,Ne.symm hil]
  have he := invariance φ h h hh h₁ h₂
  rw [map_neg,LinearMap.neg_apply] at he
  exact neg_eq_self.mp he

#print axioms perpendicular
end PairedLines
end ClassicalFPP.OrdinaryGrading
