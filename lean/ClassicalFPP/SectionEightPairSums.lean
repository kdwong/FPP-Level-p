import ClassicalFPP.SectionEightPairRoots
import ClassicalFPP.SectionEightPositions

/-! Coefficients of the two root sums, including vanishing sums at singular sites. -/
noncomputable section
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}


theorem incidence (a b : (Fin n) → (Fin n) → ℂ) (k : (Fin n)) :
    (∑ p ∈ pairs n, ((if p.1 = k then a p.1 p.2 else 0) +
      (if p.2 = k then b p.1 p.2 else 0))) =
    ∑ j, ((if k < j then a k j else 0) + (if j < k then b j k else 0)) := by
  have h₁ (i j : (Fin n)) : (if i < j then (if i = k then a i j else 0) else 0) =
      if i = k then (if i < j then a i j else 0) else 0 := by split_ifs <;> rfl
  have h₂ (i j : (Fin n)) : (if i < j then (if j = k then b i j else 0) else 0) =
      if j = k then (if i < j then b i j else 0) else 0 := by split_ifs <;> rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,pairs,Finset.sum_filter,Finset.sum_filter,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_comm]
    simp [h₁]
  simp [h₂]

variable (e : Basis (Fin n) ℂ V)

theorem difference_sum (k : (Fin n)) :
    e.repr (∑ p ∈ pairs n, difference e p) k =
      ∑ j, ((if k < j then 1 else 0 : ℂ) + (if j < k then -1 else 0)) := by
  rw [map_sum,Finsupp.finsetSum_apply]
  refine Eq.trans ?_ (incidence (fun _ _ ↦ 1) (fun _ _ ↦ -1) k)
  apply Finset.sum_congr rfl
  intro p _
  simp only [difference,map_sub,Finsupp.sub_apply,Basis.repr_self,Finsupp.single_apply]
  split_ifs <;> ring

theorem difference_count (k : (Fin n)) :
    e.repr (∑ p ∈ pairs n, difference e p) k = (n : ℂ) - 1 - 2 * k.val := by
  have hu : Finset.univ.filter (fun j ↦ k < j) = Finset.Ioi k := by ext; simp
  have hl : Finset.univ.filter (fun j ↦ j < k) = Finset.Iio k := by ext; simp
  rw [difference_sum,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,hu,hl]
  simp only [Finset.sum_const,Fin.card_Ioi,Fin.card_Iio,nsmul_eq_mul,mul_one]
  have hi : k.val ≤ n - 1 := by omega
  have hn : 1 ≤ n := by omega
  rw [Nat.cast_sub hi,Nat.cast_sub hn]
  ring

theorem difference_roots {S : Sites (Fin n)} (h : StrictAnti S.val) (k : (Fin n)) :
    e.repr (∑ p ∈ pairs n, difference e p) k =
      ∑ j, (Sites.polarity (S.val k - S.val j) : ℂ) := by
  rw [difference_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy k j with hj|rfl|hj
  · simp [hj,hj.not_gt,Sites.polarity,h hj]
  · simp [Sites.polarity]
  simp [hj,hj.not_gt,Sites.polarity,h hj,(h hj).not_gt]

theorem sumRoot_sum (s : (Fin n) → (Fin n) → ℝ) (hs : ∀ i j, s i j = s j i) (k : (Fin n)) :
    e.repr (∑ p ∈ pairs n, sumRoot e s p) k =
      ∑ j, if k = j then 0 else (s k j : ℂ) := by
  rw [map_sum,Finsupp.finsetSum_apply]
  refine Eq.trans ?_ ((incidence (fun i j ↦ (s i j : ℂ)) (fun i j ↦ (s i j : ℂ)) k).trans ?_)
  · apply Finset.sum_congr rfl
    intro p _
    simp only [sumRoot,map_smul,Finsupp.smul_apply,smul_eq_mul,map_add,Finsupp.add_apply,
      Basis.repr_self,Finsupp.single_apply]
    split_ifs <;> ring
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy k j with h|rfl|h
  · simp [h,h.not_gt,h.ne]
  · simp
  · simp [h,h.not_gt,h.ne.symm,hs j k]

end ClassicalFPP.SectionEight
