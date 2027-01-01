import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationGeneration
import Mathlib.Analysis.Real.Sqrt

/-! Reduction of a real special orthogonal matrix by real rotations. -/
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

namespace RowRotation

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "M" => Matrix I I ℝ

def Rotate (X Y : M) (i j : I) (a b : ℝ) : Prop :=
  (∀ t, Y i t = a * X i t + b * X j t) ∧
  (∀ t, Y j t = -b * X i t + a * X j t) ∧
  ∀ k, k ≠ i → k ≠ j → ∀ t, Y k t = X k t

def Pivot (X : M) (j : I) : Prop := ∀ i, X i j = (1 : M) i j

theorem pivot_row {X : M} (ho : Xᵀ * X = 1) {j : I} (hj : Pivot X j) (k : I) :
    X j k = (1 : M) j k := by
  unfold Pivot at hj
  have e := congrFun (congrFun ho j) k
  simpa [Matrix.mul_apply,hj, Matrix.one_apply] using e

theorem Rotate.preserves {X Y : M} {i j : I} {a b : ℝ}
    (e : Rotate X Y i j a b) (k : I) (hi : i ≠ k) (hj : j ≠ k) (h : Pivot X k) :
    Pivot Y k := by
  unfold Pivot at h
  intro l
  by_cases hl : l = i
  · simp [hl,e.1,h,one_apply,hi,hj]
  by_cases hl' : l = j
  · simp [hl',e.2.1,h,one_apply,hi,hj]
  exact (e.2.2 _ hl hl' _).trans (h l)

def Invariant (B : M → Prop) : Prop :=
  ∀ X, B X → ∀ i j : I, i ≠ j → ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
  ∃ Y, B Y ∧ Rotate X Y i j a b

def free (X : M) : Finset I := Finset.univ.filter fun i ↦ ¬ Pivot X i

theorem Rotate.free_subset {X Y : M} {i j : I} {a b : ℝ}
    (e : Rotate X Y i j a b) (hi : ¬ Pivot X i) (hj : ¬ Pivot X j) :
    free Y ⊆ free X := by
  intro k hk
  simp [free] at hk ⊢
  intro he
  exact hk (e.preserves _ (fun h ↦ hi (h.symm ▸ he)) (fun h ↦ hj (h.symm ▸ he)) he)

theorem column_norm {X : M} (ho : Xᵀ * X = 1) (j : I) : ∑ k, X k j ^ 2 = 1 := by
  simpa [Matrix.mul_apply,pow_two] using congrFun (congrFun ho j) j

theorem active_row {X : M} (ho : Xᵀ * X = 1) {k i : I} (hk : ¬Pivot X k)
    (hi : X i k ≠ 0) : ¬Pivot X i := by
  intro hp
  have ne : i ≠ k := fun e ↦ hk (e ▸ hp)
  exact hi ((pivot_row ho hp k).trans (Matrix.one_apply_ne ne))

variable (B : Matrix I I ℝ → Prop) (ho : ∀ X, B X → Xᵀ * X = 1) (hr : Invariant B)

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
    let p := j
    let q := i
    have hp : X p k ≠ 0 := hj
    have hq : X q k ≠ 0 := hi
    have hpq : p ≠ q := hne
    have hs : 0 < X p k ^ 2 + X q k ^ 2 := by positivity
    let z := Real.sqrt (X p k ^ 2 + X q k ^ 2)
    have hz : z ^ 2 = X p k ^ 2 + X q k ^ 2 := Real.sq_sqrt hs.le
    have hn : z ≠ 0 := (Real.sqrt_pos_of_pos hs).ne'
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
  obtain ⟨X,hX,hmin⟩ := PlaneRotation.minimum B (fun X ↦ (free X).card) hne
  by_cases e : X = 1
  · exact e ▸ hX
  obtain ⟨k,hk⟩ : ∃ k, ¬Pivot X k := by
    by_contra! h
    exact e (Matrix.ext fun i j ↦ h j i)
  obtain ⟨Y,⟨hY,hF⟩,hm⟩ := PlaneRotation.minimum (fun Y ↦ B Y ∧ free Y ⊆ free X)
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
end RowRotation
end ClassicalFPP.OrdinaryGrading
