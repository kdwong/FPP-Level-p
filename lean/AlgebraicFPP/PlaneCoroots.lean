import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralizer
import AlgebraicFPP.SpinChamberOperators

/-! Comparison of all the relative roots of the two-plane grading with
the inequalities for the signed order. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {d : Grade r}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "I₀" => moving l x h


variable {a b : Grade r} {p q : Spaces r}

/-- Every root which can change sign is a positive multiple of a
difference of two signed coordinates, including when one eigenspace
is the residual orthogonal space. -/
theorem difference_eq_signed (h₀ : ∃ z, eigenvalue z p ≠ eigenvalue z q) :
    ∃ i j : Idx, ∃ c : ℝ, 0 < c ∧
      ∀ z, eigenvalue z q - eigenvalue z p = c * (w z j - w z i) := by
  rcases p with _|(i|i) <;> rcases q with _|(j|j)
  · obtain ⟨z,hz⟩ := h₀
    exact (hz rfl).elim
  · exact ⟨.inr j,.inl j,1/2,by norm_num,by intro z; simp [eigenvalue]; ring⟩
  · exact ⟨.inl j,.inr j,1/2,by norm_num,by intro z; simp [eigenvalue]; ring⟩
  · exact ⟨.inl i,.inr i,1/2,by norm_num,by intro z; simp [eigenvalue]; ring⟩
  · exact ⟨.inl i,.inl j,1,one_pos,by intro z; rw [one_mul]; rfl⟩
  · exact ⟨.inl i,.inr j,1,one_pos,by intro z; rw [one_mul]; rfl⟩
  · exact ⟨.inr i,.inl i,1/2,by norm_num,by intro z; simp [eigenvalue]; ring⟩
  · exact ⟨.inr i,.inl j,1,one_pos,by intro z; rw [one_mul]; rfl⟩
  · exact ⟨.inr i,.inr j,1,one_pos,by intro z; rw [one_mul]; rfl⟩

theorem crossed_signed (ha : eigenvalue a.val p < eigenvalue a.val q)
    (hb : eigenvalue b.val q < eigenvalue b.val p) :
    ∃ i j : Idx, Crosses a b i j ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z, eigenvalue z q - eigenvalue z p = c * (w z j - w z i) := by
  obtain ⟨i,j,c,hc,he⟩ := difference_eq_signed (p := p) (q := q) ⟨a.val,ne_of_lt ha⟩
  refine ⟨i,j,⟨?_,?_⟩,c,hc,he⟩
  · have hpos := sub_pos.mpr ha
    rw [he] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos hc.le)
  · have hneg := sub_neg.mpr hb
    rw [he] at hneg
    exact sub_neg.mp (neg_of_mul_neg_right hneg hc.le)

theorem Forward.relative (h : Forward x a b)
    (ha : eigenvalue a.val p < eigenvalue a.val q)
    (hb : eigenvalue b.val q < eigenvalue b.val p) :
    0 ≤ eigenvalue x q - eigenvalue x p := by
  obtain ⟨i,j,hw,c,hc,he⟩ := crossed_signed ha hb
  rw [he]
  exact mul_nonneg hc.le (sub_nonneg.mpr (h i j hw))

theorem fixed_relative
    (h : ∀ i j, Crosses a b i j → w x j - w x i = w y j - w y i)
    (ha : eigenvalue a.val p < eigenvalue a.val q)
    (hb : eigenvalue b.val q < eigenvalue b.val p) :
    eigenvalue x q - eigenvalue x p = eigenvalue y q - eigenvalue y p := by
  obtain ⟨i,j,hw,c,_,he⟩ := crossed_signed ha hb
  rw [he,he,h i j hw]

#print axioms Forward.relative
end ClassicalFPP.SectionSeven.SignedOrder
