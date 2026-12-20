import ClassicalFPP.SymplecticProductEmbedding
import ClassicalFPP.SymplecticReindex
import ClassicalFPP.SectionFiveQuaternionicMatrixRange

/-! Direct sums in the original compact quaternionic groups, including rank zero. -/

noncomputable section
open Matrix

namespace ClassicalFPP.SectionFive

def quaternionicDirectSumSymplectic (s m : ℕ) :
    (endQuaternionUnitaryGroup s × endQuaternionUnitaryGroup m) →*
      Matrix.symplecticGroup (Fin (s + m)) ℂ :=
  (symplecticReindex finSumFinEquiv).toMonoidHom.comp
    (symplecticDirectSum.comp
      ((endQuaternionSymplecticHom s).prodMap (endQuaternionSymplecticHom m)))

theorem quaternionicDirectSumSymplectic_unitary (s m : ℕ)
    (g : endQuaternionUnitaryGroup s × endQuaternionUnitaryGroup m) :
    (quaternionicDirectSumSymplectic s m g).val ∈
      Matrix.unitaryGroup (Fin (s + m) ⊕ Fin (s + m)) ℂ := by
  apply symplecticReindex_unitary
  exact symplecticDirectSum_unitary _ _
    (endQuaternionMatrix_mem_unitary g.1) (endQuaternionMatrix_mem_unitary g.2)

/-- The direct sum of two original quaternionic unitary isometries,
transported through their faithful unitary symplectic matrices. -/
def quaternionicCompactDirectSum (s m : ℕ) :
    (endQuaternionUnitaryGroup s × endQuaternionUnitaryGroup m) →*
      endQuaternionUnitaryGroup (s + m) :=
  (endQuaternionCompactMatrixEquiv (s + m)).symm.toMonoidHom.comp
    ((quaternionicDirectSumSymplectic s m).codRestrict
      (endQuaternionSymplecticHom (s + m)).range
      (fun g ↦ (mem_endQuaternionSymplectic_range_iff _).mpr
        (quaternionicDirectSumSymplectic_unitary s m g)))

/-- In the faithful defining representation, the original quaternionic
direct sum is precisely the symplectic direct sum with the standard labels. -/
theorem quaternionicCompactDirectSum_matrix (s m : ℕ)
    (g : endQuaternionUnitaryGroup s × endQuaternionUnitaryGroup m) :
    endQuaternionSymplecticHom (s + m) (quaternionicCompactDirectSum s m g) =
      quaternionicDirectSumSymplectic s m g := by
  have h := (endQuaternionCompactMatrixEquiv (s + m)).apply_symm_apply
    (⟨quaternionicDirectSumSymplectic s m g,
      (mem_endQuaternionSymplectic_range_iff _).mpr
        (quaternionicDirectSumSymplectic_unitary s m g)⟩ :
      (endQuaternionSymplecticHom (s + m)).range)
  exact congrArg Subtype.val h

theorem quaternionicCompactDirectSum_injective (s m : ℕ) :
    Function.Injective (quaternionicCompactDirectSum s m) := by
  intro g h he
  have hm := congrArg (endQuaternionSymplecticHom (s + m)) he
  rw [quaternionicCompactDirectSum_matrix, quaternionicCompactDirectSum_matrix] at hm
  have hr := (symplecticReindex (S := ℂ) finSumFinEquiv).injective hm
  have hb := symplecticDirectSum_injective hr
  apply Prod.ext
  · exact endQuaternionMatrix_injective (congrArg (fun x ↦ x.1.val) hb)
  · exact endQuaternionMatrix_injective (congrArg (fun x ↦ x.2.val) hb)

end ClassicalFPP.SectionFive
