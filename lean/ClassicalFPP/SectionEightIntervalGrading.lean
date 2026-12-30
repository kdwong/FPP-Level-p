import ClassicalFPP.SectionEightDiagonalRoots
import ClassicalFPP.SectionEightRootCounts
import ClassicalFPP.SectionEightContract

/-! The parabolic attached to a longest retained interval is obtained
by setting the signed contents of the retained sites equal to zero.
The resulting grading is adapted to every chamber refining the sites. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
variable {n d : ℕ} {t : ℤ} {S : Sites (Fin n)}
local notation "J" => Fin n ⊕ Fin n

namespace Sites
def shifted (S : Sites (Fin n)) (i : Fin n) : ℝ := (S.val i : ℝ) / 2

theorem shifted_strict {m : Fin n → ℤ} (hm : Antitone m)
    (hp : ∀ i j, m i % 2 = m j % 2) : StrictAnti (ofWeight m hm hp).shifted := by
  intro i j hij
  unfold shifted
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact_mod_cast (show (ofWeight m hm hp).val j < (ofWeight m hm hp).val i by
    have := hm hij.le
    have : i.val < j.val := hij
    simp only [ofWeight]
    omega)

def grading (S : Sites (Fin n)) (d : ℕ) (i : Fin n) := contract d (S.signedContent i)

theorem grading_order (S : Sites (Fin n)) (d : ℕ) (i j : J)
    (h : DiagonalChamber.entry S.shifted j ≤ DiagonalChamber.entry S.shifted i) :
    DiagonalChamber.entry (S.grading d) j ≤ DiagonalChamber.entry (S.grading d) i := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [DiagonalChamber.entry,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,shifted,grading] at h ⊢
  · apply contract_mono d
    apply S.signed_mono
    exact_mod_cast (show (S.val j : ℝ) ≤ S.val i by linarith)
  · have he : 0 ≤ S.val i + S.val j := by
      exact_mod_cast (show 0 ≤ (S.val i : ℝ) + S.val j by linarith)
    linarith [contract_sum d (S.signed_sum_nonneg he)]
  · have he : S.val i + S.val j ≤ 0 := by
      exact_mod_cast (show (S.val i : ℝ) + S.val j ≤ 0 by linarith)
    linarith [contract_sum_neg d (S.signed_sum_nonpos he)]
  apply neg_le_neg
  apply contract_mono d
  apply S.signed_mono
  exact_mod_cast (show (S.val i : ℝ) ≤ S.val j by linarith)
end Sites

namespace Longest

theorem grading_apply (L : Longest S d t) (i : Fin n) :
    S.grading d i = if i ∈ Set.range L.index then 0 else S.signedContent i := by
  split
  · exact (L.contracted_iff i).mpr ‹_›
  exact L.contracted_outside ‹_›

theorem grading_ne_zero (L : Longest S d t) (hd : d < n) :
    ∃ i, S.grading d i ≠ 0 := by
  by_contra! h
  have hs : Function.Surjective L.index := fun i ↦ (L.contracted_iff i).mp (h i)
  have hc := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  exact hd.not_ge hc

end Longest

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {C : StarCoordinates D n}

namespace DiagonalChamber
variable (T : DiagonalChamber C S.shifted)

theorem grading_adapted (d : ℕ) (α : T.cartan.h.root) (hα : T.cartan.rootBase.IsPos α) :
    0 ≤ (α.val (T.element (S.grading d))).re := by
  obtain ⟨i,j,he⟩ := T.root_element α
  have ha := T.element_adapted α hα
  rw [he,Complex.ofReal_re,sub_nonneg] at ha ⊢
  exact S.grading_order d i j ha

end DiagonalChamber
end ClassicalFPP.SectionEight
