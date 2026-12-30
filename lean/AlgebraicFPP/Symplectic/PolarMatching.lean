import AlgebraicFPP.Symplectic.PolarFrame
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.NormNum

/-! Matching the two rows of one general linear block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

namespace Frame

private theorem third {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : c = b := by
  revert h k
  cases a <;> cases b <;> cases c <;> decide

variable (s : I → Bool) (b : Bool)
  (e : {i // s i = b} ↪ {i // s i ≠ b})

private def interchange (i : I) : I :=
  if h : s i = b then (e ⟨i,h⟩).val
  else if k : ∃ a, (e a).val = i then k.choose.val else i

private theorem interchange_left (a : {i // s i = b}) :
    interchange s b e a.val = (e a).val := by
  simp [interchange,a.property]

private theorem interchange_right (a : {i // s i = b}) :
    interchange s b e (e a).val = a.val := by
  have hh : ∃ x, (e x).val = (e a).val := ⟨a,rfl⟩
  rw [interchange,dif_neg (e a).property,dif_pos hh]
  exact congrArg Subtype.val (e.injective (Subtype.ext hh.choose_spec))

private theorem interchange_involutive : Function.Involutive (interchange s b e) := by
  intro i
  by_cases h : s i = b
  · have he : interchange s b e i = (e ⟨i,h⟩).val := interchange_left s b e ⟨i,h⟩
    rw [he,interchange_right]
  by_cases k : ∃ a, (e a).val = i
  · obtain ⟨a,rfl⟩ := k
    rw [interchange_right,interchange_left]
  simp [interchange,h,k]

private def perm : Equiv.Perm I :=
  Function.Involutive.toPerm _ (interchange_involutive s b e)

private theorem perm_cross (i : I) (hi : perm s b e i ≠ i) : s (perm s b e i) ≠ s i := by
  change s (interchange s b e i) ≠ s i
  by_cases h : s i = b
  · rw [interchange,dif_pos h,h]
    exact (e ⟨i,h⟩).property
  by_cases k : ∃ a, (e a).val = i
  · obtain ⟨a,rfl⟩ := k
    rw [interchange_right,a.property]
    exact Ne.symm (e a).property
  exact (hi (show interchange s b e i = i by rw [interchange,dif_neg h,dif_neg k])).elim

variable [Fintype I]

/-- Match all entries in the chosen row. When the rows are of equal
length the permutation has no fixed point. -/
theorem exists_of_embedding :
    ∃ D : Frame s, (∀ i, s i = b → D.mate i ≠ i) ∧
      (Function.Surjective e → ∀ i, D.mate i ≠ i) := by
  let p := perm s b e
  have hpp : Function.Involutive p := interchange_involutive s b e
  have hleft (i : I) (h : s i = b) : s (p i) ≠ b := by
    change s (interchange s b e i) ≠ b
    rw [interchange,dif_pos h]
    exact (e ⟨i,h⟩).property
  let q := fun i ↦ if s i = b then (Fintype.equivFin I i).val + 1 else 0
  have q_ne (i) (h : s i = b) : q i ≠ 0 := by simp [q,h]
  have q_zero (i) (h : s i ≠ b) : q i = 0 := if_neg h
  have hq (i j) (hi : s i = b) (he : q i = q j) : i = j := by
    by_cases hj : s j = b
    · apply (Fintype.equivFin I).injective
      apply Fin.ext
      simpa only [q,if_pos hi,if_pos hj,Nat.add_right_cancel_iff] using he
    exact (q_ne i hi (he.trans (q_zero j hj))).elim
  let d (i : I) : ℂ := q i - (q (p i) : ℂ)
  have hd (i j) (hi : s i = b) (hj : s j ≠ b) (h : d j ^ 2 = d i ^ 2) : j = p i := by
    simp only [d,q_zero _ (hleft i hi),q_zero _ hj,Nat.cast_zero,zero_sub,sub_zero,neg_sq] at h
    have he : q i ^ 2 = q (p j) ^ 2 := by exact_mod_cast h.symm
    have hy := hq i (p j) hi (Nat.pow_left_injective (by decide : 2 ≠ 0) he)
    rw [hy,hpp j]
  have hm (i) (h : s i = b) : p i ≠ i := fun he ↦ hleft i h ((congrArg s he).trans h)
  refine ⟨⟨p,hpp,perm_cross s b e,d,?_,?_,?_⟩,hm,?_⟩
  · intro i
    simp only [d,hpp i,neg_sub]
  · intro i
    change ((q i : ℂ) - q (p i) = 0 ↔ p i = i)
    rw [sub_eq_zero,Nat.cast_inj]
    constructor
    · intro h
      by_contra hn
      have hn' := perm_cross s b e i hn
      by_cases hi : s i = b
      · exact hn (hq i (p i) hi h).symm
      have hp : s (p i) = b := by
        change s (p i) ≠ s i at hn'
        exact third hi hn'.symm
      exact hn (hq (p i) i hp h.symm)
    · intro h
      rw [h]
  · intro i j hij hn he
    apply hn
    by_cases hi : s i = b
    · exact hd i j hi (fun h ↦ hij (hi.trans h.symm)) he
    have hj : s j = b := third hi hij
    have hp := hd j i hj hi he.symm
    exact (hpp j).symm.trans (congrArg p hp.symm)
  · intro hs i
    change p i ≠ i
    by_cases hi : s i = b
    · exact hm i hi
    obtain ⟨a,ha⟩ := hs ⟨i,hi⟩
    have he : (e a).val = i := congrArg Subtype.val ha
    have hpi : p i = a.val := (congrArg p he.symm).trans (interchange_right s b e a)
    exact fun h ↦ hi ((congrArg s (h.symm.trans hpi)).trans a.property)

end Frame
end ClassicalFPP.PolarRestriction
