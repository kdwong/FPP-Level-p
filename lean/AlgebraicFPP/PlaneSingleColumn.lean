import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrthogonalReduction

/-! Elimination in a column of a complex orthogonal matrix. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneRotation

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "M" => Matrix I I ℂ

theorem minimum {Z : Type} (P : Z → Prop) (f : Z → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have he : ∃ n, ∃ x, P x ∧ f x = n := h.elim fun x hx ↦ ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec he
  exact ⟨x,hx,fun y hy ↦ e.trans_le (Nat.find_min' he ⟨y,hy,rfl⟩)⟩

theorem column_norm {X : M} (ho : Xᵀ * X = 1) (j : I) : ∑ k, X k j ^ 2 = 1 := by
  simpa [Matrix.mul_apply,pow_two] using congrFun (congrFun ho j) j

theorem active_row {X : M} (ho : Xᵀ * X = 1) {k i : I} (hk : ¬Pivot X k)
    (hi : X i k ≠ 0) : ¬Pivot X i := by
  intro hp
  have ne : i ≠ k := fun e ↦ hk (e ▸ hp)
  exact hi ((pivot_row ho hp k).trans (Matrix.one_apply_ne ne))

variable (B : Matrix I I ℂ → Prop) (ho : ∀ X, B X → Xᵀ * X = 1) (hr : Invariant B)

def supp (X : M) (k : I) : Finset I := Finset.univ.filter fun i ↦ X i k ≠ 0

include hr ho in
theorem one_entry {X : M} (hX : B X) (k : I)
    (hm : ∀ Y, B Y → free Y ⊆ free X → (supp X k).card ≤ (supp Y k).card)
    (hk : ¬ Pivot X k) :
    ∃ i, X i k ^ 2 = 1 ∧ ∀ j, j ≠ i → X j k = 0 := by
  have hh := ho X hX
  have h := column_norm hh k
  obtain ⟨i,hi⟩ : ∃ i, X i k ≠ 0 := by
    by_contra! he
    simp [he] at h
  have hz (j : I) (hne : j ≠ i) : X j k = 0 := by
    by_contra hj
    obtain ⟨p,q,hp,hq,hpq,hs⟩ := reduction_pair (fun j ↦ X j k) h hj hi hne
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (X p k ^ 2 + X q k ^ 2) zero_lt_two
    have hn : z ≠ 0 := fun e ↦ hs (by simpa [e] using hz.symm)
    obtain ⟨Y,hY,e⟩ := hr X hX p q hpq (X p k / z) (X q k / z) (by
      rw [div_pow,div_pow,←add_div,←hz,div_self (pow_ne_zero 2 hn)])
    have ha := hm Y hY (e.free_subset (active_row hh hk hp) (active_row hh hk hq))
    refine (not_lt_of_ge ha) (Finset.card_lt_card ?_)
    have ht : Y q k = 0 := by rw [e.2.1]; ring
    constructor
    · intro l hl
      simp [supp] at hl ⊢
      by_cases he : l = p
      · exact he.symm ▸ hp
      by_cases hf : l = q
      · subst l; exact hq
      rwa [e.2.2 _ he hf] at hl
    · intro hsub
      have hq' : q ∈ supp X k := by simpa [supp] using hq
      have := hsub hq'
      simp [supp,ht] at this
  refine ⟨i,?_,hz⟩
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro j _ he; rw [hz j he]; norm_num
  · simp

#print axioms one_entry
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
