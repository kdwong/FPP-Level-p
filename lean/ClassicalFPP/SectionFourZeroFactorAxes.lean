import ClassicalFPP.SectionFourContentLevelProductAxes

/-! The zero-content symplectic factor and its original ordered axes. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour
variable {n : ℕ} (c : Fin n → ℝ)

/-- All original nonzero axes, retaining their original order. -/
def nonzeroContentIndexSet : Finset (Fin n) := Finset.univ.filter (fun i ↦ c i ≠ 0)

private def zeroContentAxisEquiv :
    Fin (contentLevelIndexSet c 0).card ≃ {i : Fin n // c i = 0} :=
  ((contentLevelIndexSet c 0).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i ↦ by simp [contentLevelIndexSet])

private def nonzeroContentAxisEquiv :
    Fin (nonzeroContentIndexSet c).card ≃ {i : Fin n // c i ≠ 0} :=
  ((nonzeroContentIndexSet c).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i ↦ by simp [nonzeroContentIndexSet])

/-- The original axes split into all nonzero axes and the zero-content
symplectic factor. Each part retains increasing original order. -/
def zeroContentProductAxes : Fin n ≃
    Fin (nonzeroContentIndexSet c).card ⊕ Fin (contentLevelIndexSet c 0).card :=
  (Equiv.sumCompl (fun i : Fin n ↦ c i = 0)).symm.trans
    ((Equiv.sumCongr (zeroContentAxisEquiv c).symm (nonzeroContentAxisEquiv c).symm).trans
      (Equiv.sumComm _ _))

theorem zeroContentProductAxes_zero
    (i : Fin (contentLevelIndexSet c 0).card) :
    (zeroContentProductAxes c).symm (.inr i) = contentLevelIndex c 0 i := by
  simp [zeroContentProductAxes, zeroContentAxisEquiv, Equiv.sumCompl_apply_inl,
    contentLevelIndex, Finset.orderEmbOfFin, Finset.orderIsoOfFin]

theorem zeroContentProductAxes_nonzero
    (i : Fin (nonzeroContentIndexSet c).card) :
    c ((zeroContentProductAxes c).symm (.inl i)) ≠ 0 := by
  change c ((Equiv.sumCompl (fun i : Fin n ↦ c i = 0))
    (.inr ((nonzeroContentAxisEquiv c) i))) ≠ 0
  simpa only [Equiv.sumCompl_apply_inr] using ((nonzeroContentAxisEquiv c) i).property

theorem zeroContentProductAxes_nonzero_mono :
    StrictMono (fun i : Fin (nonzeroContentIndexSet c).card ↦
      (zeroContentProductAxes c).symm (.inl i)) := by
  have he (i : Fin (nonzeroContentIndexSet c).card) :
      (zeroContentProductAxes c).symm (.inl i) =
        (nonzeroContentIndexSet c).orderEmbOfFin rfl i := by
    simp [zeroContentProductAxes, nonzeroContentAxisEquiv, Equiv.sumCompl_apply_inr,
      Finset.orderEmbOfFin, Finset.orderIsoOfFin]
  intro i j hij
  simpa only [he] using ((nonzeroContentIndexSet c).orderEmbOfFin rfl).strictMono hij

theorem zeroContentProductAxes_zero_grading :
    c ∘ (zeroContentProductAxes c).symm ∘ Sum.inr = 0 := by
  funext i
  exact (congrArg c (zeroContentProductAxes_zero c i)).trans (contentLevelIndex_level c 0 i)

theorem zeroContentProductAxes_zero_mono :
    StrictMono (fun i : Fin (contentLevelIndexSet c 0).card ↦
      (zeroContentProductAxes c).symm (.inr i)) := by
  intro i j hij
  simpa only [zeroContentProductAxes_zero] using (contentLevelIndex c 0).strictMono hij

theorem zeroContentProductAxes_abs_disjoint
    (i : Fin (nonzeroContentIndexSet c).card) (j : Fin (contentLevelIndexSet c 0).card) :
    |c ((zeroContentProductAxes c).symm (.inl i))| ≠
      |c ((zeroContentProductAxes c).symm (.inr j))| := by
  rw [zeroContentProductAxes_zero c j, contentLevelIndex_level c 0 j, abs_zero]
  exact abs_ne_zero.mpr (zeroContentProductAxes_nonzero c i)

end ClassicalFPP.SectionFour
