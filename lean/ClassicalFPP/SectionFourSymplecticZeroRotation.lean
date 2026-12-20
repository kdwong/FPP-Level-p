import ClassicalFPP.SectionFourSymplecticFormReindex

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]

def zeroSymplecticShuffle (Z I : Type*) :
    ((Z ⊕ I) ⊕ (Z ⊕ I)) ≃ ((Z ⊕ Z) ⊕ (I ⊕ I)) :=
  Equiv.sumSumSumComm Z I Z I

def zeroSymplecticReindex :
    Matrix ((Z ⊕ I) ⊕ (Z ⊕ I)) ((Z ⊕ I) ⊕ (Z ⊕ I)) ℝ ≃ₐ[ℝ]
      Matrix ((Z ⊕ Z) ⊕ (I ⊕ I)) ((Z ⊕ Z) ⊕ (I ⊕ I)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (zeroSymplecticShuffle Z I)

/-- The explicit coordinate reordering carries the ORIGINAL standard
symplectic form to the direct sum of its zero and nonzero symplectic forms. -/
theorem zeroSymplecticReindex_J :
    zeroSymplecticReindex (Matrix.J (Z ⊕ I) ℝ) =
      Matrix.fromBlocks (Matrix.J Z ℝ) 0 0 (Matrix.J I ℝ) := by
  ext ((z | i) | (z | i)) ((w | j) | (w | j)) <;>
    simp [zeroSymplecticReindex, zeroSymplecticShuffle, Matrix.reindex_apply,
      Matrix.reindex, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Equiv.sumSumSumComm]

def symplecticZeroExtendedRotation (a : I → ℝ) :
    Matrix ((Z ⊕ I) ⊕ (Z ⊕ I)) ((Z ⊕ I) ⊕ (Z ⊕ I)) ℝ :=
  weightedRotation (Sum.elim (fun _ : Z ↦ 0) a)

/-- The actual rotation with its zero axes becomes precisely the direct
sum zero extension of the original nonzero rotation. -/
theorem zeroSymplecticReindex_rotation (a : I → ℝ) :
    zeroSymplecticReindex (symplecticZeroExtendedRotation (Z := Z) a) =
      zeroRotationExtension (Z := Z ⊕ Z) (weightedRotation a) := by
  ext ((z | i) | (z | i)) ((w | j) | (w | j)) <;>
    simp [zeroSymplecticReindex, zeroSymplecticShuffle, Matrix.reindex_apply,
      Matrix.reindex, symplecticZeroExtendedRotation, weightedRotation,
      zeroRotationExtension, Matrix.fromBlocks, Matrix.diagonal_apply, Equiv.sumSumSumComm]

def signedSymplecticRotationInverse (ε c : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  weightedRotationInverse (fun i ↦ ε i * c i)

private theorem signed_level_ne_zero (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i) (i : I) : ε i * c i ≠ 0 := by
  apply mul_ne_zero ?_ (ne_of_gt (hc i))
  intro hi
  have he := hε i
  rw [hi, zero_mul] at he
  exact zero_ne_one he

theorem signedSymplecticRotation_mul_inverse (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i) :
    signedWeightedSymplecticRotation ε c * signedSymplecticRotationInverse ε c = 1 :=
  weightedRotation_mul_inverse _ (signed_level_ne_zero ε c hε hc)

theorem signedSymplecticRotation_inverse_mul (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i) :
    signedSymplecticRotationInverse ε c * signedWeightedSymplecticRotation ε c = 1 :=
  weightedRotation_inverse_mul _ (signed_level_ne_zero ε c hε hc)

end ClassicalFPP.SectionFour
