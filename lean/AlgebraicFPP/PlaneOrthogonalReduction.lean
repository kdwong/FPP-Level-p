import SharedGK.Modules.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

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

theorem reduction_pair (v : I → ℂ) (hv : ∑ i, v i ^ 2 = 1)
    {a b : I} (ha : v a ≠ 0) (hb : v b ≠ 0) (hab : a ≠ b) :
    ∃ i j, v i ≠ 0 ∧ v j ≠ 0 ∧ i ≠ j ∧ v i ^ 2 + v j ^ 2 ≠ 0 := by
  by_contra! h
  have h₀ := h a b ha hb hab
  have hz (k : I) (hk : k ≠ a) (hk' : k ≠ b) : v k = 0 := by
    by_contra hn
    apply pow_ne_zero 2 ha
    linear_combination (h₀ + h k a hn ha hk - h k b hn hb hk') / 2
  have e : ∑ i, v i ^ 2 = ∑ i ∈ ({a,b} : Finset I), v i ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    rw [hz k hk.1 hk.2]
    norm_num
  rw [e,Finset.sum_pair hab,h₀] at hv
  exact zero_ne_one hv

def Rotate (X Y : M) (i j : I) (a b : ℂ) : Prop :=
  (∀ t, Y i t = a * X i t + b * X j t) ∧
  (∀ t, Y j t = -b * X i t + a * X j t) ∧
  ∀ k, k ≠ i → k ≠ j → ∀ t, Y k t = X k t

def Pivot (X : M) (j : I) : Prop := ∀ i, X i j = (1 : M) i j

theorem pivot_row {X : M} (ho : Xᵀ * X = 1) {j : I} (hj : Pivot X j) (k : I) :
    X j k = (1 : M) j k := by
  unfold Pivot at hj
  have e := congrFun (congrFun ho j) k
  simpa [Matrix.mul_apply,hj, Matrix.one_apply] using e

theorem Rotate.preserves {X Y : M} {i j : I} {a b : ℂ}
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
  ∀ X, B X → ∀ i j : I, i ≠ j → ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 →
  ∃ Y, B Y ∧ Rotate X Y i j a b

def free (X : M) : Finset I := Finset.univ.filter fun i ↦ ¬ Pivot X i

theorem Rotate.free_subset {X Y : M} {i j : I} {a b : ℂ}
    (e : Rotate X Y i j a b) (hi : ¬ Pivot X i) (hj : ¬ Pivot X j) :
    free Y ⊆ free X := by
  intro k hk
  simp [free] at hk ⊢
  intro he
  exact hk (e.preserves _ (fun h ↦ hi (h.symm ▸ he)) (fun h ↦ hj (h.symm ▸ he)) he)

#print axioms reduction_pair
#print axioms Rotate.free_subset
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
