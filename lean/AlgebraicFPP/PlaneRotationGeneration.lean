import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSingleColumn

/-! Generation of the complex special orthogonal group by rotations. -/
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

theorem spare_row {X : M} (ho : Xᵀ * X = 1) (hd : det X = 1) (k : I)
    (hk : ¬Pivot X k) : ∃ j, j ≠ k ∧ ¬ Pivot X j := by
  by_contra! h
  have e : X = Matrix.diagonal (fun i ↦ if i = k then X k k else 1) := by
    ext i j
    by_cases hj : j = k
    · subst j
      by_cases hi : i = k
      · subst i; simp
      rw [pivot_row ho (h i hi),diagonal_apply,if_neg hi,one_apply_ne hi]
    rw [h j hj i,diagonal_apply,one_apply]
    by_cases he : i = j <;> simp [he,hj]
  have hx : X k k = 1 := by
    rw [e,det_diagonal] at hd
    simpa using hd
  apply hk
  intro i
  rw [e,diagonal_apply,hx,one_apply]
  simp

theorem gain {B : M → Prop} (ho : ∀ X, B X → Xᵀ * X = 1)
    (hd : ∀ X, B X → det X = 1) (hr : Invariant B) {X : M} (hX : B X) (k : I)
    (hm : ∀ Y, B Y → free Y ⊆ free X → (supp X k).card ≤ (supp Y k).card)
    (hk : ¬ Pivot X k) : ∃ Y, B Y ∧ free Y ⊂ free X := by
  obtain ⟨i,hi,hz⟩ := one_entry B ho hr hX k hm hk
  obtain ⟨j,hj,hp,hs⟩ : ∃ j, j ≠ k ∧ ¬ Pivot X j ∧ (i = k ∨ i = j) := by
    by_cases e : i = k
    · obtain ⟨j,hj,hp⟩ := spare_row (ho _ hX) (hd _ hX) k hk
      exact ⟨j,hj,hp,Or.inl e⟩
    · exact ⟨i,e,active_row (ho _ hX) hk (fun z ↦ by simp [z] at hi),Or.inr rfl⟩
  have ha : X k k ^ 2 + X j k ^ 2 = 1 := by
    rcases hs with rfl|rfl
    · simpa [hz j hj] using hi
    · simpa [hz k (Ne.symm hj)] using hi
  obtain ⟨Y,hY,e⟩ := hr X hX k j (Ne.symm hj) (X k k) (X j k) ha
  have hYk : Pivot Y k := by
    intro l
    by_cases hl : l = k
    · rw [hl,e.1,one_apply_eq]; simpa [pow_two] using ha
    by_cases hj' : l = j
    · rw [hj',e.2.1,one_apply_ne hj]; ring
    rw [e.2.2 _ hl hj',hz,one_apply_ne hl]
    rcases hs with rfl|rfl
    · exact hl
    · exact hj'
  refine ⟨Y,hY,e.free_subset hk hp,fun e' ↦ ?_⟩
  have := e' (show k ∈ free X by simp [free,hk])
  simp [free,hYk] at this

theorem generation {B : M → Prop} (ho : ∀ X, B X → Xᵀ * X = 1)
    (hd : ∀ X, B X → det X = 1) (hr : Invariant B) (hne : ∃ X, B X) : B 1 := by
  obtain ⟨X,hX,hmin⟩ := minimum B (fun X ↦ (free X).card) hne
  by_cases e : X = 1
  · exact e ▸ hX
  obtain ⟨k,hk⟩ : ∃ k, ¬Pivot X k := by
    by_contra! h
    exact e (Matrix.ext fun i j ↦ h j i)
  obtain ⟨Y,⟨hY,hF⟩,hm⟩ := minimum (fun Y ↦ B Y ∧ free Y ⊆ free X)
    (fun Y ↦ (supp Y k).card) ⟨X,hX,Finset.Subset.refl _⟩
  have eq := Finset.eq_of_subset_of_card_le hF (hmin Y hY)
  have hy : ¬Pivot Y k := by
    have he : k ∈ free Y := eq.symm ▸ (show k ∈ free X by simp [free,hk])
    simpa [free] using he
  obtain ⟨W,hW,hW'⟩ := gain ho hd hr hY k
    (fun Z hZ h ↦ hm Z ⟨hZ,h.trans hF⟩) hy
  rw [eq] at hW'
  exact False.elim ((not_lt_of_ge (hmin _ hW)) (Finset.card_lt_card hW'))

#print axioms generation
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
