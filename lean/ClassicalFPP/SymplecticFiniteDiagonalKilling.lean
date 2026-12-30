import SharedGK.Modules.Basic
import ClassicalFPP.SymplecticAxisKilling
import ClassicalFPP.SectionFiveExchangePlaneEmbedding

/-! Section 4's diagonal Killing formula for arbitrary finite symplectic coordinate sets. -/

noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

namespace ClassicalFPP
attribute [local instance] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- Relabelling the defining coordinates transports the existing
skew-adjoint matrix Lie subalgebra. -/
def symplecticCoordinateLieReindex (e : I ≃ J) :
    LieAlgebra.Symplectic.sp I ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp J ℂ :=
  SectionFive.symplecticCoordinateLieEquiv e

@[simp] theorem symplecticCoordinateLieReindex_apply (e : I ≃ J)
    (X : LieAlgebra.Symplectic.sp I ℂ) :
    (symplecticCoordinateLieReindex e X).val = symplecticCoordinateReindex e X.val := rfl

/-- The same relabelling transports a prescribed symplectic diagonal. -/
theorem symplecticCoordinateLieReindex_diagonal (e : I ≃ J) (a : I → ℂ) :
    symplecticCoordinateLieReindex e (SectionFour.symplecticLevi (Matrix.diagonal a)) =
      SectionFour.symplecticLevi (Matrix.diagonal (a ∘ e.symm)) :=
  SectionFive.symplecticCoordinateLieEquiv_diagonal e a

/-- The prescribed long coroot is relabelled by the same coordinate map. -/
theorem symplecticCoordinateLieReindex_axisCoroot (e : I ≃ J) (i : I) :
    symplecticCoordinateLieReindex e (SectionFour.symplecticAxisCoroot i) =
      SectionFour.symplecticAxisCoroot (e i) := by
  apply Subtype.ext
  rw [symplecticCoordinateLieReindex_apply]
  ext (j | j) (k | k) <;>
    simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
      SectionFour.symplecticAxisCoroot, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single,
      Equiv.symm_apply_eq, eq_comm]
  all_goals
    have hj : j = e i ↔ i = e.symm j := e.symm_apply_eq.symm.trans eq_comm
    have hk : k = e i ↔ i = e.symm k := e.symm_apply_eq.symm.trans eq_comm
    simp [hj, hk]

/-- Section 4's formula is unchanged under any finite relabelling of the
symplectic axes. No new formula for the Killing form is assumed. -/
theorem killingForm_symplecticDiagonal_finite
    (X : LieAlgebra.Symplectic.sp I ℂ) (a : I → ℂ) (i : I) :
    killingForm ℂ (LieAlgebra.Symplectic.sp I ℂ) X (SectionFour.symplecticLevi (Matrix.diagonal a)) =
      killingForm ℂ (LieAlgebra.Symplectic.sp I ℂ)
        (SectionFour.symplecticAxisCoroot i) (SectionFour.symplecticAxisCoroot i) *
        ∑ j, X.val (.inl j) (.inl j) * a j := by
  let e := Fintype.equivFin I
  let F := symplecticCoordinateLieReindex e
  rw [← killingForm_of_equiv_apply F X (SectionFour.symplecticLevi (Matrix.diagonal a)),
    symplecticCoordinateLieReindex_diagonal, SectionFour.killingForm_symplecticDiagonal _ _ (e i),
    ← killingForm_of_equiv_apply F (SectionFour.symplecticAxisCoroot i) (SectionFour.symplecticAxisCoroot i),
    symplecticCoordinateLieReindex_axisCoroot]
  congr 1
  change (∑ j : Fin (Fintype.card I), X.val (.inl (e.symm j)) (.inl (e.symm j)) * a (e.symm j)) = _
  exact e.symm.sum_comp (fun j ↦ X.val (.inl j) (.inl j) * a j)

end ClassicalFPP
