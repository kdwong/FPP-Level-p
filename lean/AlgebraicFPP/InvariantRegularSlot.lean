import AlgebraicFPP.InvariantExtension

/-! At a regular element, infinitesimal invariance removes a tangent direction from a partially diagonal value. -/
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
namespace InvariantAt
local notation "τ" => SymmetricPower.tprod ℂ
local notation "I" => Fin n

theorem update_equal (x : I → g) (i l : I) (h : x i = x l) (Y : g) :
    τ (Function.update x l Y) = τ (Function.update x i Y) := by
  have he : Function.update x l Y = fun j ↦ Function.update x i Y (Equiv.swap i l j) := by
    funext j
    by_cases h₀ : i = l
    · subst l; simp
    by_cases hj : j = i
    · subst j
      rw [Equiv.swap_apply_left,Function.update_of_ne h₀,Function.update_of_ne (Ne.symm h₀),h]
    by_cases hk : j = l
    · subst j
      rw [Equiv.swap_apply_right,Function.update_self,Function.update_self]
    rw [Equiv.swap_apply_of_ne_of_ne hj hk,Function.update_of_ne hj,Function.update_of_ne hk]
  rw [he,SymmetricPower.tprod_equiv]

/-- If all values with variable slots in s vanish, then inserting an
orbit tangent at one further slot also gives zero. -/
theorem tangent_slot (f : Module.Dual ℂ (Sym[ℂ]^n g)) (Z H : g)
    (hf : InvariantAt f Z) (p : Submodule ℂ g)
    (hs : ∀ X ∈ p, ⁅Z,X⁆ ∈ p) (s : Finset (I))
    (hz : ∀ y : I → g, (∀ i, y i ∈ p) → (∀ i, i ∉ s → y i = H) → f (τ y) = 0)
    (x : I → g) (hx : ∀ i, x i ∈ p) (he : ∀ i, i ∉ s → x i = H)
    (i : I) (hi : i ∉ s) : f (τ (Function.update x i ⁅Z,H⁆)) = 0 := by
  let D (l : I) := f (τ (Function.update x l ⁅Z,x l⁆))
  have hzero (l : I) (hl : l ∈ s) : D l = 0 := by
    apply hz
    · intro j
      by_cases hj : j = l
      · subst j; rw [Function.update_self]; exact hs _ (hx _)
      rw [Function.update_of_ne hj]; exact hx _
    intro j hj
    rw [Function.update_of_ne (show j ≠ l from fun e ↦ hj (e.symm ▸ hl)),he j hj]
  have hall : ∑ l ∈ sᶜ, D l = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (hf x)
    intro l _ hl
    exact hzero l (by simpa using hl)
  have hc (l : I) (hl : l ∈ sᶜ) : D l = f (τ (Function.update x i ⁅Z,H⁆)) := by
    have hl' := he l (Finset.mem_compl.mp hl)
    unfold D
    rw [hl',update_equal x i l ((he i hi).trans hl'.symm)]
  rw [Finset.sum_congr rfl hc,Finset.sum_const,nsmul_eq_mul] at hall
  have hp : (sᶜ : Finset (I)).Nonempty := ⟨i,Finset.mem_compl.mpr hi⟩
  exact (mul_eq_zero.mp hall).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hp).ne')

end InvariantAt

end ClassicalFPP.ABPTV
