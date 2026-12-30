import AlgebraicFPP.InvariantProduct

/-! The multiplicative monoid of restrictions of invariant homogeneous polynomials. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : W →ₗ[ℂ] g)

theorem diagonalValue_smul (f : Module.Dual ℂ (Sym[ℂ]^n g)) (a : ℂ) (X : g) :
    diagonalValue f (a • X) = diagonalValue f X * a^n := by
  have he := (SymmetricPower.tprod ℂ (ι := Fin n) (M := g)).map_smul_univ
    (fun _ ↦ a) (fun _ ↦ X)
  rw [diagonalValue,he,map_smul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_comm]
  rfl

theorem invariant_constant :
    ∃ f : Module.Dual ℂ (Sym[ℂ]^0 g), (∀ X, InvariantAt f X) ∧
      ∀ Y, diagonalValue f Y = 1 := by
  let T : MultilinearMap ℂ (fun _ : Fin 0 ↦ g) ℂ :=
    MultilinearMap.constOfIsEmpty ℂ _ 1
  obtain ⟨f,hf,_⟩ := existsUnique_symmetricPower_lift T (fun _ _ ↦ rfl)
  exact ⟨f,fun _ x ↦ by simp,fun _ ↦ hf _⟩

/-- Restrictions along the linear map φ, in arbitrary homogeneous degree. -/
def restrictedInvariants : Submonoid (W → ℂ) where
  carrier := {a | ∃ (m : ℕ) (f : Module.Dual ℂ (Sym[ℂ]^m g)),
    (∀ X, InvariantAt f X) ∧ ∀ y, a y = diagonalValue f (φ y)}
  one_mem' := by
    obtain ⟨f,hf,h⟩ := invariant_constant (g := g)
    exact ⟨0,f,hf,fun y ↦ (h (φ y)).symm⟩
  mul_mem' := by
    rintro a b ⟨i,f,hf,ha⟩ ⟨j,h,hh,hb⟩
    obtain ⟨F,hF,he⟩ := InvariantAt.exists_product f h hf hh
    exact ⟨i+j,F,hF,fun y ↦ by rw [Pi.mul_apply,ha,hb,he]⟩

end ClassicalFPP.ABPTV
