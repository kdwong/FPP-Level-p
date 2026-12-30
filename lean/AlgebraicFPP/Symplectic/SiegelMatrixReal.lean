import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import ClassicalFPP.ParabolicCoordinateConjugation

/-! The real Lie involution on the quaternionic Siegel algebra in unitary coordinates. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelMatrixRealOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "l₀" => quaternionicSiegelRealLie ε hε
local notation "E" => quaternionicSiegelMatrixCoordinates p q
local notation "A" => Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p + q))

private theorem siegel_signature_diagonal :
    (A) ((Matrix.diagonal ε).map (algebraMap ℝ ℂ)) = unitarySignatureMatrix p q := by
  change ((Matrix.diagonal ε).map (algebraMap ℝ ℂ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = _
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [signaturePlaneSign, Matrix.diagonal_apply, unitarySignatureMatrix,
      unitaryBlockDiagonal, Matrix.fromBlocks, Matrix.one_apply, Matrix.neg_apply] <;> split <;> simp_all

theorem siegelMatrix_conjugation (Y : quaternionicSiegelComplexLie p q) :
    (E) (realLieConjugation (l₀) Y) =
      -(unitarySignatureMatrix p q * ((E) Y).conjTranspose * unitarySignatureMatrix p q) := by
  let e := quaternionicSiegelComplexification ε hε
  change (A) (quaternionicSiegelComplexification ε hε (complexificationConjugation (l₀) Y)) =
    -(unitarySignatureMatrix p q * ((A) (e Y)).conjTranspose * unitarySignatureMatrix p q)
  rw [quaternionicSiegelComplexification_conjugation]
  let D := (Matrix.diagonal ε).map (algebraMap ℝ ℂ)
  change (A) (-D * star (e Y) * D) = _
  have hd : (A) D = unitarySignatureMatrix p q := siegel_signature_diagonal p q
  have hs : (A) (star (e Y)) = ((A) (e Y)).conjTranspose := rfl
  rw [map_mul, map_mul, map_neg, hd, hs, Matrix.neg_mul, Matrix.neg_mul]

end ClassicalFPP.SectionFive
