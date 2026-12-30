import SharedGK.Modules.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A product satisfying the shifted reflection equations for an ordered row. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {n : ℕ} {R : Type} [CommRing R]
local notation "I" => Fin (n+1)

/-- The factor indexed by $(i,j)$ corresponds to the difference
$x_i-x_j$ for $i<j$, the sum $x_i+x_j$ for $j<i$, and $x_i$ on
the diagonal. Only differences occur in the unsigned case. -/
def factor (b : Bool) (a c : R) (x : I → R) (p : I × I) : R :=
  if p.1 < p.2 then a + (x p.1 - x p.2)
  else if b then
    if p.1 = p.2 then c + x p.1 else a + (x p.1 + x p.2)
  else 1

def product (b : Bool) (a c : R) (x : I → R) : R :=
  ∏ p, factor b a c x p

/-- All factors except the indicated one agree under reindexing. -/
theorem product_change {α : Type} [Fintype α] (f g : α → R)
    (e : Equiv.Perm α) (i : α) (h : ∀ j, j ≠ i → f j = g (e j)) :
    f i * ∏ j, g j = g (e i) * ∏ j, f j := by
  have he : ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ Finset.univ.erase i, g (e j) :=
    Finset.prod_congr rfl fun j hj ↦ h j (Finset.mem_erase.mp hj).1
  rw [← Equiv.prod_comp e g,
    ← Finset.mul_prod_erase _ (fun j ↦ g (e j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ i),he,mul_left_comm]

private def pairSwap (i : Fin n) : Equiv.Perm (I × I) :=
  let e := Equiv.swap i.castSucc i.succ
  (Equiv.prodCongr e e).trans (Equiv.swap (i.castSucc,i.succ) (i.succ,i.castSucc))

private theorem pairSwap_fixed (i : Fin n) :
    pairSwap i (i.castSucc,i.succ) = (i.castSucc,i.succ) ∧
    pairSwap i (i.succ,i.castSucc) = (i.succ,i.castSucc) := by
  simp [pairSwap]

private theorem pairSwap_other (i : Fin n) (k l : I)
    (hk : (k,l) ≠ (i.castSucc,i.succ)) (hl : (k,l) ≠ (i.succ,i.castSucc)) :
    let e := Equiv.swap i.castSucc i.succ
    pairSwap i (k,l) = (e k,e l) ∧ (e k < e l ↔ k < l) := by
  intro e
  have hn : (e k,e l) ≠ (i.castSucc,i.succ) := by
    intro h
    have ht := congrArg (Equiv.prodCongr e e) h
    exact hl (by simpa [e] using ht)
  have hm : (e k,e l) ≠ (i.succ,i.castSucc) := by
    intro h
    have ht := congrArg (Equiv.prodCongr e e) h
    exact hk (by simpa [e] using ht)
  refine ⟨Equiv.swap_apply_of_ne_of_ne hn hm,?_⟩
  have hk' : ¬ (k = i.castSucc ∧ l = i.succ) := fun h ↦ hk (Prod.ext h.1 h.2)
  have hl' : ¬ (k = i.succ ∧ l = i.castSucc) := fun h ↦ hl (Prod.ext h.1 h.2)
  have hi : i.castSucc.val+1 = i.succ.val := rfl
  simp only [e,Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The product satisfies the adjacent reflection equation, without
any restriction on $a$ or on the differences of coordinates. -/
theorem product_exchange (b : Bool) (a c : R) (x : I → R) (i : Fin n) :
    (a + (x i.castSucc - x i.succ)) *
      product b a c (x ∘ Equiv.swap i.castSucc i.succ) =
    (a - (x i.castSucc - x i.succ)) * product b a c x := by
  let e := Equiv.swap i.castSucc i.succ
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have he : ∀ p : I × I, p ≠ (i.castSucc,i.succ) →
      factor b a c x p = factor b a c (x ∘ e) (pairSwap i p) := by
    rintro ⟨k,l⟩ h
    by_cases ht : (k,l) = (i.succ,i.castSucc)
    · rw [ht,(pairSwap_fixed i).2]
      simp [factor,e,hi.not_gt,hi.ne',add_comm]
    obtain ⟨hp,hlt⟩ := pairSwap_other i k l h ht
    rw [hp]
    simp only [factor,Function.comp_apply,hlt,e,Equiv.swap_apply_self,
      Equiv.apply_eq_iff_eq]
  have ht := product_change (factor b a c x) (factor b a c (x ∘ e)) (pairSwap i)
    (i.castSucc,i.succ) he
  rw [(pairSwap_fixed i).1] at ht
  have hs : a + (x i.succ - x i.castSucc) = a - (x i.castSucc - x i.succ) := by
    rw [← neg_sub,← sub_eq_add_neg]
  unfold product
  simpa only [factor,hi,if_true,Function.comp_apply,e,Equiv.swap_apply_left,
    Equiv.swap_apply_right,hs] using ht

end ClassicalFPP.ShiftedAlternant
