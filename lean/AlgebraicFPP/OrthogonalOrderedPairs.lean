import AlgebraicFPP.AngularPairedSums

/-! Restricting type A roots to opposite planes with zero coordinates.
Each zero contributes each positive plane weight twice. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.PairedSums
variable {V : Type*} [AddCommGroup V] {n : ℕ}

def withZeros (m : ℕ) (w : Fin n → V) : Fin m ⊕ Fin n ⊕ Fin n → V :=
  Sum.elim 0 (signed w)

theorem ordered_withZeros {t : Fin n → ℝ} (ho : StrictAnti t) (hp : ∀ i, 0 < t i)
    (w : Fin n → V) (m : ℕ) :
    (∑ i, ∑ j, if withZeros m t j < withZeros m t i then
      withZeros m w i - withZeros m w j else 0) =
      ((triangle w + triangle w) - (∑ i, w i) + m • ∑ i, w i) +
      ((triangle w + triangle w) - (∑ i, w i) + m • ∑ i, w i) := by
  have hn (i) := neg_neg_of_pos (hp i)
  have hz (i : Fin m) :
      (∑ j, if withZeros m t j < withZeros m t (.inl i) then
        withZeros m w (.inl i) - withZeros m w j else 0) = ∑ i, w i := by
    simp [withZeros,signed,Fintype.sum_sum_type,hn,fun i ↦ (hp i).not_gt]
  have ht (i : Fin n ⊕ Fin n) :
      (∑ j, if withZeros m t j < withZeros m t (.inr i) then
        withZeros m w (.inr i) - withZeros m w j else 0) =
        m • (if 0 < signed t i then signed w i else 0) +
        ∑ j, if signed t j < signed t i then signed w i - signed w j else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [withZeros,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,sub_zero,
      sum_const,card_univ,Fintype.card_fin]
    rfl
  have hp' : (∑ i, if 0 < signed t i then signed w i else 0) = ∑ i, w i := by
    simp [signed,Fintype.sum_sum_type,hp,fun i ↦ (hn i).not_gt]
  rw [Fintype.sum_sum_type]
  simp only [hz,ht,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    ← Finset.smul_sum,hp',ordered_pairs ho hp w]
  abel

end ClassicalFPP.SectionNine.PairedSums
