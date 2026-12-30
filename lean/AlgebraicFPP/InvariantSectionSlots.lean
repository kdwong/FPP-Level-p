import AlgebraicFPP.InvariantRegularSlot

/-! Multilinear determination by a single regular point of a linear section. -/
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
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (p : Submodule ℂ g)
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : W →ₗ[ℂ] g)
  (hp : ∀ y, φ y ∈ p) (hs : ∀ Y : k, ∀ X ∈ p, ⁅j Y,X⁆ ∈ p)
  (w : W) (h : ∀ X ∈ p, ∃ y : W, ∃ A : k, X = φ y + ⁅j A,φ w⁆)
  {n : ℕ}
local notation "τ" => SymmetricPower.tprod ℂ
local notation "I" => Fin n
local notation "H" => φ w

include hp h in
theorem vanish_by_tangent_slots (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (hr : ∀ x : I → g, (∀ i, x i ∈ LinearMap.range φ) → f (τ x) = 0)
    (s : Finset (I))
    (ht : ∀ x : I → g, (∀ i, x i ∈ p) → (∀ i, i ∉ s → x i = H) →
      ∀ i ∈ s, ∀ A, f (τ (Function.update x i ⁅j A,H⁆)) = 0) :
    ∀ x : I → g, (∀ i, x i ∈ p) → (∀ i, i ∉ s → x i = H) → f (τ x) = 0 := by
  have haux (t : Finset (I)) : t ⊆ s → ∀ x : I → g, (∀ i, x i ∈ p) →
      (∀ i, i ∉ s → x i = H) → (∀ i, i ∉ t → x i ∈ LinearMap.range φ) → f (τ x) = 0 := by
    induction t using Finset.induction_on with
    | empty => exact fun _ x _ _ hx ↦ hr x (fun i ↦ hx i (Finset.notMem_empty _))
    | @insert i t hi ih =>
      intro hsub x hx he hx'
      have his := hsub (Finset.mem_insert_self i t)
      obtain ⟨y,A,hy⟩ := h (x i) (hx i)
      have h₁ : f (τ (Function.update x i (φ y))) = 0 := by
        refine ih (fun l hl ↦ hsub (Finset.mem_insert_of_mem hl)) _ ?_ ?_ ?_
        · intro l
          by_cases hl : l = i
          · subst l; rw [Function.update_self]; exact hp y
          rw [Function.update_of_ne hl]; exact hx l
        · intro l hl
          rw [Function.update_of_ne (show l ≠ i from fun e ↦ hl (e.symm ▸ his)),he l hl]
        intro l hl
        by_cases hli : l = i
        · subst l; rw [Function.update_self]; exact ⟨y,rfl⟩
        rw [Function.update_of_ne hli]
        exact hx' l (by simp [hli,hl])
      have h₂ := ht x hx he i his A
      have heq : Function.update x i (φ y + ⁅j A,H⁆) = x := by
        rw [← hy,Function.update_eq_self]
      exact (congrArg (fun z ↦ f (τ z)) heq).symm.trans (by
        rw [MultilinearMap.map_update_add,map_add,h₁,h₂,add_zero])
  intro x hx he
  exact haux s (Finset.Subset.refl _) x hx he (fun i hi ↦ ⟨w,(he i hi).symm⟩)

include hp hs h in
theorem vanish_on_regular_section (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (hf : ∀ Z, InvariantAt f (j Z))
    (hr : ∀ x : I → g, (∀ i, x i ∈ LinearMap.range φ) → f (τ x) = 0)
    (x : I → g) (hx : ∀ i, x i ∈ p) : f (τ x) = 0 := by
  have haux (s : Finset (I)) : ∀ y : I → g, (∀ i, y i ∈ p) →
      (∀ i, i ∉ s → y i = H) → f (τ y) = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      apply vanish_by_tangent_slots j p φ hp w h f hr s
      intro y hy he i hi A
      let u := Function.update y i (H)
      have hu (l : I) : u l ∈ p := by
        by_cases hl : l = i
        · subst l; simp only [u,Function.update_self]; exact hp w
        simpa only [u,Function.update_of_ne hl] using hy l
      have he' (l : I) (hl : l ∉ s.erase i) : u l = H := by
        by_cases hli : l = i
        · subst l; exact Function.update_self _ _ _
        exact (Function.update_of_ne hli _ _).trans
          (he l (fun hls ↦ hl (Finset.mem_erase.mpr ⟨hli,hls⟩)))
      have ha := InvariantAt.tangent_slot f (j A) (H) (hf A) p (hs A) (s.erase i)
        (ih _ (Finset.erase_ssubset hi)) u hu he' i (Finset.notMem_erase _ _)
      simpa only [u,Function.update_idem] using ha
  exact haux Finset.univ x hx (by simp)

end ClassicalFPP.ABPTV
