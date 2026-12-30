import ClassicalFPP.SectionEightRefineLevel

/-! The intermediate proper parabolic obtained by refining one unitary summand. -/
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

namespace DiagonalChamber
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {C : StarCoordinates D n} (T : DiagonalChamber C S.shifted)

theorem component_nonnegative (a : ℝ) (α : T.cartan.h.root)
    (h : 0 ≤ (α.val (T.element S.signedContent)).re) :
    0 ≤ (α.val (T.element (S.componentGrade a))).re := by
  obtain ⟨i,j,he⟩ := T.root_element α
  rw [he,Complex.ofReal_re,sub_nonneg] at h ⊢
  rw [S.component_entry,S.component_entry]
  exact S.refineLevel_monotone a h

theorem component_unitary (a : ℝ) (α : T.cartan.h.root)
    (h : 0 ≤ (α.val (T.element (S.componentGrade a))).re) :
    0 ≤ (α.val (T.element S.unitaryGrade)).re := by
  obtain ⟨i,j,he⟩ := T.root_element α
  rw [he,Complex.ofReal_re,sub_nonneg] at h ⊢
  rw [← S.unitary_of_component a i,← S.unitary_of_component a j]
  exact contentChainGrading_monotone S.signedContent h

theorem component_proper (a : ℝ) (L : Longest S d t) (hd : d < n) :
    nonnegativeRootSubalgebra T.cartan.h (T.element (S.componentGrade a)) ≠ ⊤ := by
  obtain ⟨i,hi⟩ := L.grading_ne_zero hd
  have hu : S.unitaryGrade i ≠ 0 := (S.unitaryGrade_ne_zero i).mpr fun he ↦
    hi (by simp [Sites.grading,he,contract])
  have hn : S.componentGrade a i ≠ 0 := by
    intro h
    apply hu
    have he := S.unitary_of_component a (.inl i)
    change contentChainGrading S.signedContent (S.componentGrade a i) = S.unitaryGrade i at he
    rw [h,contentChainGrading_zero] at he
    exact he.symm
  have hw : T.weights (.inl i) (T.element (S.componentGrade a)) ≠ 0 := by
    rw [T.weights_element]
    exact_mod_cast hn
  exact (exists_negative_root_of_grading (H := T.element (S.componentGrade a))
    T.cartan.rootSystem (T.real_root _) (T.weights (.inl i)) hw).elim
      (negative_root_proper T.cartan _)

end DiagonalChamber

end ClassicalFPP.SectionEight
