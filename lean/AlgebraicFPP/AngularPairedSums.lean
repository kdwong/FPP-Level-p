import AlgebraicFPP.AngularHalfSums

/-! Positive differences in the order determined by opposite real rows. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.PairedSums
variable {V : Type*} [AddCommGroup V] {n : ℕ}

def signed (w : Fin n → V) : Fin n ⊕ Fin n → V := Sum.elim w (-w)

theorem ordered_pairs {t : Fin n → ℝ} (ho : StrictAnti t) (hp : ∀ i, 0 < t i)
    (w : Fin n → V) :
    (∑ i, ∑ j, if signed t j < signed t i then signed w i - signed w j else 0) =
      ((triangle w + triangle w) - (∑ i, w i)) +
      ((triangle w + triangle w) - (∑ i, w i)) := by
  have ha (i j : Fin n) : -t j < t i := (neg_neg_of_pos (hp j)).trans (hp i)
  have hb (i j : Fin n) : ¬ t j < -t i := (ha j i).not_gt
  have hc (i j : Fin n) : t j < t i ↔ i < j := ho.lt_iff_gt
  have he : (∑ i, ∑ j, if j < i then w j - w i else 0) = differences w := by
    rw [sum_comm]
    rfl
  have hn (i j : Fin n) : -w i + w j = w j - w i := by abel
  rw [← full]
  simp only [Fintype.sum_sum_type,signed,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    ha,hb,neg_lt_neg_iff,hc,if_true,if_false,sub_neg_eq_add,hn,
    sum_const_zero,sum_add_distrib]
  simp only [he,add_zero,add_assoc,differences]

end ClassicalFPP.SectionNine.PairedSums
