import AlgebraicFPP.OrientedUnitaryLevel
import ClassicalFPP.PairedMatrixRoots
import ClassicalFPP.UnitaryMatrixCoordinates

/-! The ordered positive eigenvectors of an interval are arranged
according to the two definite subspaces of the real quadratic form. -/

noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionFour

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  (R : GradedRows α β ε δ t z p q)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))
local notation "c₁" => ((c₀) ∘ s.unitaryAxis R)

namespace PlaneSigns

theorem unitaryAxis_top (i : Fin p) : (c₁) ((y₁) i) = true := by
  rw [Function.comp_apply, unitaryAxis, Equiv.symm_apply_apply, positiveAxis, s.color]
  rfl

theorem unitaryAxis_bottom (j : Fin q) : (c₁) ((y₂) j) = false := by
  rw [Function.comp_apply, unitaryAxis, Equiv.symm_apply_apply, positiveAxis, s.color]
  rfl

theorem unitaryAxis_signature :
    unitarySignatureMatrix p q = Matrix.diagonal (fun i ↦ rowSign ((c₁) i)) := by
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective j
  cases i <;> cases j <;>
    simp only [diagonal_apply,(finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).injective.eq_iff,
      s.unitaryAxis_top R,s.unitaryAxis_bottom R] <;>
    simp [rowSign,unitarySignatureMatrix,unitaryBlockDiagonal,fromBlocks,one_apply,neg_apply,
      diagonal_apply] <;> (try split) <;> norm_num <;> simp_all

theorem unitaryAxis_fixed (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ) :
    matrixTheta (c₁) (unitaryBlockDiagonal X Y) = unitaryBlockDiagonal X Y := by
  apply (matrixTheta_eq_self_iff _ _).mpr
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective j
  cases i <;> cases j <;> simp only [s.unitaryAxis_top R,s.unitaryAxis_bottom R] <;>
    simp [unitaryBlockDiagonal,fromBlocks]

theorem unitaryAxis_blocks (X : Matrix (Fin (p+q)) (Fin (p+q)) ℂ) (hx : matrixTheta (c₁) X = X) :
    X = unitaryBlockDiagonal (fun i j ↦ X ((y₁) i) ((y₁) j))
      (fun i j ↦ X ((y₂) i) ((y₂) j)) := by
  have hz := (matrixTheta_eq_self_iff _ _).mp hx
  ext i j
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective i
    <;> obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective j
  · simp [unitaryBlockDiagonal]
  · rw [hz _ _ (by simp only [s.unitaryAxis_top R,s.unitaryAxis_bottom R]; decide)]
    simp [unitaryBlockDiagonal]
  · rw [hz _ _ (by simp only [s.unitaryAxis_top R,s.unitaryAxis_bottom R]; decide)]
    simp [unitaryBlockDiagonal]
  simp [unitaryBlockDiagonal]

end PlaneSigns
end ClassicalFPP.SectionSix
