import ClassicalFPP.SectionEightIntervalParabolic
import ClassicalFPP.SectionFourContentChainGrading

/-! The coarsening whose nonzero grades index the maximal positive
chains of folded contents. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionFour SectionSix

variable {n d : ℕ} {t : ℤ} {S : Sites (Fin n)}

namespace Sites
variable (S : Sites (Fin n))

def unitaryGrade (i : Fin n) : ℝ :=
  contentChainGrading S.signedContent (S.signedContent i)

theorem unitary_entry (i : Fin n ⊕ Fin n) :
    DiagonalChamber.entry S.unitaryGrade i =
      contentChainGrading S.signedContent (DiagonalChamber.entry S.signedContent i) := by
  cases i <;> simp [DiagonalChamber.entry,unitaryGrade,contentChainGrading_odd]

theorem unitaryGrade_ne_zero (i : Fin n) :
    S.unitaryGrade i ≠ 0 ↔ S.signedContent i ≠ 0 :=
  contentChainGrading_ne_zero_iff _ _

end Sites

namespace DiagonalChamber
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {C : StarCoordinates D n} (T : DiagonalChamber C S.shifted)

theorem unitary_nonnegative (α : T.cartan.h.root)
    (h : 0 ≤ (α.val (T.element S.signedContent)).re) :
    0 ≤ (α.val (T.element S.unitaryGrade)).re := by
  obtain ⟨i,j,he⟩ := T.root_element α
  rw [he,Complex.ofReal_re,sub_nonneg] at h ⊢
  rw [S.unitary_entry,S.unitary_entry]
  exact contentChainGrading_monotone S.signedContent h

theorem unitary_adapted (α : T.cartan.h.root) (hα : T.cartan.rootBase.IsPos α) :
    0 ≤ (α.val (T.element S.unitaryGrade)).re := by
  apply T.unitary_nonnegative
  have h : S.grading 0 = S.signedContent := by
    funext i
    simp [Sites.grading,contract]
  rw [← h]
  exact T.grading_adapted 0 α hα

theorem unitary_proper (L : Longest S d t) (hd : d < n) :
    nonnegativeRootSubalgebra T.cartan.h (T.element S.unitaryGrade) ≠ ⊤ := by
  obtain ⟨i,hi⟩ := L.grading_ne_zero hd
  have hu : S.unitaryGrade i ≠ 0 := (S.unitaryGrade_ne_zero i).mpr fun he ↦
    hi (by simp [Sites.grading,he,contract])
  have hn : T.weights (.inl i) (T.element S.unitaryGrade) ≠ 0 := by
    rw [T.weights_element]
    exact_mod_cast hu
  exact (exists_negative_root_of_grading (H := T.element S.unitaryGrade)
    T.cartan.rootSystem (T.real_root _) (T.weights (.inl i)) hn).elim
      (negative_root_proper T.cartan _)

end DiagonalChamber
end ClassicalFPP.SectionEight
