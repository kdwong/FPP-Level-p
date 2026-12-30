import AlgebraicFPP.InvariantOuterProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization

/-! Polarization of the product of two invariant homogeneous polynomials. -/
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
namespace InvariantAt
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {m n : ℕ}
  (f : Module.Dual ℂ (Sym[ℂ]^m g)) (h : Module.Dual ℂ (Sym[ℂ]^n g))
local notation "I" => Fin m ⊕ Fin n
local notation "J" => Fin (m+n)
local notation "τ" => SymmetricPower.tprod ℂ
open MultilinearMap

theorem outer_permuted (X : g) (hf : InvariantAt f X) (hh : InvariantAt h X)
    (x : J → g) (e : I ≃ J) :
    ∑ i, outer f h (Function.update x i ⁅X,x i⁆ ∘ e) = 0 := by
  rw [← Equiv.sum_comp e]
  simp_rw [Function.update_comp_eq_of_injective x e.injective]
  exact outer_invariant f h X hf hh (x ∘ e)

theorem exists_product (hf : ∀ X, InvariantAt f X) (hh : ∀ X, InvariantAt h X) :
    ∃ F : Module.Dual ℂ (Sym[ℂ]^(m+n) g), (∀ X, InvariantAt F X) ∧
      ∀ Y, diagonalValue F Y = diagonalValue f Y * diagonalValue h Y := by
  classical
  let e₀ : I ≃ J := finSumFinEquiv
  let c : ℂ := ((m+n).factorial : ℂ)⁻¹
  let A : MultilinearMap ℂ (fun _ : J ↦ g) ℂ :=
    c • ∑ e : Equiv.Perm (J), (outer f h).domDomCongr (e₀.trans e)
  have hA (x : J → g) : A x =
      c * ∑ e : Equiv.Perm (J), outer f h (x ∘ (e₀.trans e)) := by
    simp only [A,smul_apply,sum_apply,domDomCongr_apply,smul_eq_mul,Function.comp_def]
  have hperm (e : Equiv.Perm (J)) (x : J → g) : A (x ∘ e) = A x := by
    rw [hA,hA]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun _ ↦ rfl)
  obtain ⟨F,hF,_⟩ := existsUnique_symmetricPower_lift A hperm
  refine ⟨F,?_,?_⟩
  · intro X x
    simp_rw [hF,hA]
    rw [← Finset.mul_sum,Finset.sum_comm]
    have hz (e : Equiv.Perm (J)) := outer_permuted f h X (hf X) (hh X) x (e₀.trans e)
    rw [Finset.sum_eq_zero (fun e _ ↦ hz e),mul_zero]
  intro Y
  rw [diagonalValue,hF,hA]
  simp only [outer_apply,Function.comp_def,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,c]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),one_mul]
  rfl

end InvariantAt

end ClassicalFPP.ABPTV
