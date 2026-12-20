import ClassicalFPP.SectionFiveQuaternionicSplitElement

/-! The two explicit defining eigenvectors on each quaternionic split line. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)

/-- The two complex coordinates on the positive split eigenspace of a paired
quaternionic line, in the original defining coordinates. -/
def quaternionicResidualSplitVector (i : Fin s) : (ℂ × ℂ) →ₗ[ℂ] (Idx → ℂ) where
  toFun z := Sum.elim
    (Sum.elim (Pi.single (i.castAdd m) z.1) (Pi.single i z.1))
    (Sum.elim (Pi.single (i.castAdd m) z.2) (Pi.single i (-z.2)))
  map_add' z w := by
    ext ((j | j) | (j | j)) <;> simp [Pi.single_apply]
    all_goals split_ifs <;> simp [add_comm]
  map_smul' a z := by
    ext ((j | j) | (j | j)) <;> simp [Pi.single_apply]
    all_goals split_ifs <;> try simp

theorem quaternionicResidualSplitVector_injective (i : Fin s) :
    Function.Injective (quaternionicResidualSplitVector s m i) := by
  intro z w he
  apply Prod.ext
  · simpa only [quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Pi.single_eq_same] using
      congrArg (fun v : Idx → ℂ ↦ v (.inl (.inl (i.castAdd m)))) he
  · simpa only [quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Sum.elim_inl, Pi.single_eq_same] using
      congrArg (fun v : Idx → ℂ ↦ v (.inr (.inl (i.castAdd m)))) he

/-- Each paired quaternionic line contributes a two-dimensional complex
subspace of defining eigenvectors of the actual real split matrix. -/
theorem quaternionicResidualSplitVector_eigen (d : Fin s → ℝ) (i : Fin s) (z : ℂ × ℂ) :
    (quaternionicResidualSplitElement s m d).val.val.mulVec
        (quaternionicResidualSplitVector s m i z) =
      (d i : ℂ) • quaternionicResidualSplitVector s m i z := by
  change (SectionFour.symplecticLeviMatrix
    (Matrix.fromBlocks 0 (quaternionicResidualSplitBlock s m d)
      (quaternionicResidualSplitBlock s m d).conjTranspose 0)).mulVec _ = _
  simp only [SectionFour.symplecticLeviMatrix, Matrix.fromBlocks_transpose,
    quaternionicResidualSplitVector, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero,
    Matrix.neg_mulVec, Matrix.mulVec_single]
  ext ((j | j) | (j | j)) <;>
    simp [quaternionicResidualSplitBlock, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Pi.single_apply, Fin.castAdd_inj] <;>
    split_ifs <;> simp_all [mul_comm]

end ClassicalFPP.SectionFive
