import ClassicalFPP.SplitSymplecticEndCompactIntersection

/-! The symplectic-end compact group on the original real symplectic matrices. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The unitary realization of the original real compact symplectic group,
with the active coordinate distinguished before reindexing. -/
def endActualRealCompactHomeomorph :
    Matrix.unitaryGroup (Unit ⊕ J) ℂ ≃ₜ*
      symplecticOrthogonalSubgroup (Fin (Fintype.card (Unit ⊕ J))) :=
  (endUnitaryReindexHomeomorph (Fintype.equivFin (Unit ⊕ J))).trans
    endUnitaryRealCompactHomeomorph

/-- The compact line stabilizer as a subgroup of the original real
symplectic compact group. -/
def endActualCompactIntersectionInclusion :
    endCompactIntersectionProduct J →*
      symplecticOrthogonalSubgroup (Fin (Fintype.card (Unit ⊕ J))) :=
  endActualRealCompactHomeomorph.toMulEquiv.toMonoidHom.comp
    endCompactIntersectionInclusion

theorem endActualCompactIntersectionInclusion_injective :
    Function.Injective (endActualCompactIntersectionInclusion (J := J)) := by
  intro c d h
  apply endCompactIntersectionInclusion_injective
  exact endActualRealCompactHomeomorph.injective h

/-- In the original real compact group, the compact line stabilizer is the
transport of the realified active-line stabilizer. -/
theorem endActualCompactIntersection_range :
    Set.range (endActualCompactIntersectionInclusion (J := J)) =
      {g : symplecticOrthogonalSubgroup (Fin (Fintype.card (Unit ⊕ J))) |
        ∃ a : ℝ,
          complexMatrixRealification (endActualRealCompactHomeomorph.symm g).val *ᵥ
              Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ) =
            a • Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ)} := by
  ext g
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := Set.ext_iff.mp compactIntersection_range_eq_real_active_line
      (endCompactIntersectionInclusion c) |>.mp ⟨c, rfl⟩
    refine ⟨a, ?_⟩
    change complexMatrixRealification
      (endActualRealCompactHomeomorph.symm
        (endActualRealCompactHomeomorph (endCompactIntersectionInclusion c))).val *ᵥ
        Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ) =
      a • Pi.single (Sum.inl (Sum.inl ())) (1 : ℝ)
    simpa only [ContinuousMulEquiv.symm_apply_apply] using ha
  · rintro ⟨a, ha⟩
    have hmem : endActualRealCompactHomeomorph.symm g ∈
        Set.range (endCompactIntersectionInclusion (J := J)) := by
      rw [compactIntersection_range_eq_real_active_line]
      exact ⟨a, ha⟩
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    apply endActualRealCompactHomeomorph.symm.injective
    change endActualRealCompactHomeomorph.symm
      (endActualRealCompactHomeomorph (endCompactIntersectionInclusion c)) =
        endActualRealCompactHomeomorph.symm g
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hc

end ClassicalFPP.SplitSymplecticEnd
