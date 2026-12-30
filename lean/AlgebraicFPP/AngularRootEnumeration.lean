import AlgebraicFPP.AngularHalfSums

/-! Enumeration of the compact positive roots of type C by coordinate pairs. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionNine.PairedSums
variable {V : Type*} [AddCommGroup V] {n : ℕ}
  (x : Fin n → V) (F : Fin n → V →+ ℂ)
  (hx : ∀ i j, F i (x j) = if i = j then 1 else 0)

def below (n : ℕ) := univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
def onOrBelow (n : ℕ) := univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
def minus (p : Fin n × Fin n) := x p.1 - x p.2
def plus (p : Fin n × Fin n) := x p.1 + x p.2

include hx

theorem minus_injective : Set.InjOn (minus x) (below n) := by
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab he
  have hi : i < j := by simpa [below] using hij
  change x i - x j = x a - x b at he
  have ha : i = a := by
    by_contra hn
    have h := congrArg (F i) he
    rw [map_sub,map_sub,hx,hx,hx,hx,if_pos rfl,if_neg hi.ne,if_neg hn] at h
    split at h <;> norm_num at h
  subst a
  have hb := congrArg (F j) (sub_right_inj.mp he)
  have : j = b := by
    by_contra hn
    rw [hx,hx,if_pos rfl,if_neg hn] at hb
    exact one_ne_zero hb
  exact Prod.ext rfl this

theorem plus_injective : Set.InjOn (plus x) (onOrBelow n) := by
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab he
  have hi : i ≤ j := by simpa [onOrBelow] using hij
  have ha : a ≤ b := by simpa [onOrBelow] using hab
  change x i + x j = x a + x b at he
  have h₁ : i = a ∨ i = b := by
    by_contra! ht
    have h := congrArg (F i) he
    rw [map_add,map_add,hx,hx,hx,hx,if_pos rfl,if_neg ht.1,if_neg ht.2] at h
    split at h <;> norm_num at h
  have h₂ : a = i ∨ a = j := by
    by_contra! ht
    have h := congrArg (F a) he
    rw [map_add,map_add,hx,hx,hx,hx,if_pos rfl,if_neg ht.1,if_neg ht.2] at h
    split at h <;> norm_num at h
  have hai : i = a := by omega
  subst a
  have hb := congrArg (F j) (add_left_cancel he)
  have : j = b := by
    by_contra hn
    rw [hx,hx,if_pos rfl,if_neg hn] at hb
    exact one_ne_zero hb
  exact Prod.ext rfl this

theorem disjoint_images :
    Disjoint ((below n).image (minus x)) ((onOrBelow n).image (plus x)) := by
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hv
  obtain ⟨⟨a,b⟩,_,he⟩ := mem_image.mp hv'
  have hi : i < j := by simpa [below] using hij
  change x a + x b = x i - x j at he
  have h := congrArg (F j) he
  rw [map_add,map_sub,hx,hx,hx,hx,if_pos rfl,if_neg hi.ne.symm] at h
  split_ifs at h <;> norm_num at h

theorem sum_pair_roots :
    (∑ v ∈ ((below n).image (minus x) ∪ (onOrBelow n).image (plus x)), v) =
      triangle x + triangle x := by
  rw [sum_union (disjoint_images x F hx),sum_image (minus_injective x F hx),
    sum_image (plus_injective x F hx),← compact]
  simp only [below,onOrBelow,minus,plus,sum_filter,Fintype.sum_prod_type,differences,sums]

end ClassicalFPP.SectionNine.PairedSums
