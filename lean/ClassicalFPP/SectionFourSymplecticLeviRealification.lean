import ClassicalFPP.SectionSixUnitaryGroups
import Mathlib.Algebra.Lie.Classical

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "C" => Matrix I I ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℝ

def signatureSwitch (ε : I → ℝ) : M :=
  Matrix.fromBlocks 1 0 0 (Matrix.diagonal ε)

def signedSymplecticRotation (ε : I → ℝ) : M :=
  weightedRotation ε

theorem signatureSwitch_transpose (ε : I → ℝ) :
    (signatureSwitch ε).transpose = signatureSwitch ε := by
  simp [signatureSwitch, Matrix.fromBlocks_transpose]

theorem signatureSwitch_squared (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signatureSwitch ε * signatureSwitch ε = 1 := by
  have hD : Matrix.diagonal ε * Matrix.diagonal ε = (1 : Matrix I I ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [hε] using (Matrix.diagonal_one (n := I) (α := ℝ))
  simp [signatureSwitch, Matrix.fromBlocks_multiply, hD]

/-- The original signed compact rotation is obtained by conjugating J. -/
theorem signatureSwitch_J (ε : I → ℝ) :
    signatureSwitch ε * Matrix.J I ℝ * signatureSwitch ε = signedSymplecticRotation ε := by
  simp [signatureSwitch, signedSymplecticRotation, weightedRotation, Matrix.J,
    Matrix.fromBlocks_multiply]

def signatureConjugation (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) : M ≃ₐ[ℝ] M where
  toFun X := signatureSwitch ε * X * signatureSwitch ε
  invFun X := signatureSwitch ε * X * signatureSwitch ε
  left_inv X := by
    simp only [← Matrix.mul_assoc, signatureSwitch_squared ε hε, Matrix.one_mul]
    simp only [Matrix.mul_assoc, signatureSwitch_squared ε hε, Matrix.mul_one]
  right_inv X := by
    simp only [← Matrix.mul_assoc, signatureSwitch_squared ε hε, Matrix.one_mul]
    simp only [Matrix.mul_assoc, signatureSwitch_squared ε hε, Matrix.mul_one]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (signatureSwitch ε) (signatureSwitch ε),
      signatureSwitch_squared ε hε, Matrix.one_mul]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, signatureSwitch_squared ε hε]

theorem signatureConjugation_apply (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (X : M) :
    signatureConjugation ε hε X = signatureSwitch ε * X * signatureSwitch ε := rfl

theorem signatureConjugation_involutive (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Involutive (signatureConjugation ε hε) :=
  (signatureConjugation ε hε).left_inv

def signedComplexRealification (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) : C →ₐ[ℝ] M :=
  (signatureConjugation ε hε).toAlgHom.comp complexMatrixRealification

theorem signedComplexRealification_injective (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Injective (signedComplexRealification ε hε) :=
  (signatureConjugation ε hε).injective.comp complexMatrixRealification_injective

private theorem signatureSwitch_form (ε : I → ℝ) :
    signatureSwitch ε * Matrix.J I ℝ * signatureSwitch ε =
      doubledRealForm (Matrix.diagonal ε) * Matrix.J I ℝ := by
  rw [signatureSwitch_J]
  change Matrix.fromBlocks 0 (-Matrix.diagonal ε) (Matrix.diagonal ε) 0 =
    Matrix.fromBlocks (Matrix.diagonal ε) 0 0 (Matrix.diagonal ε) *
      Matrix.fromBlocks 0 (-1) 1 0
  rw [Matrix.fromBlocks_multiply]
  simp

private theorem mul_J_injective : Function.Injective (fun X : M ↦ X * Matrix.J I ℝ) := by
  intro X Y h
  have he := congrArg (fun Z : M ↦ Z * Matrix.J I ℝ) h
  simpa only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one,
    neg_inj] using he

private theorem signed_symplectic_form_identity (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (X : C) :
    (signedComplexRealification ε hε X).transpose * Matrix.J I ℝ *
        signedComplexRealification ε hε X =
      signatureConjugation ε hε
        (((complexMatrixRealification X).transpose * doubledRealForm (Matrix.diagonal ε) *
          complexMatrixRealification X) * Matrix.J I ℝ) := by
  let P := signatureSwitch ε
  let A := complexMatrixRealification X
  let K := doubledRealForm (Matrix.diagonal ε)
  have hP : P.transpose = P := signatureSwitch_transpose ε
  have hform : P * Matrix.J I ℝ * P = K * Matrix.J I ℝ := signatureSwitch_form ε
  have hAJ : Matrix.J I ℝ * A = A * Matrix.J I ℝ :=
    (complexMatrixRealification_commute_J X).eq.symm
  change (P * A * P).transpose * Matrix.J I ℝ * (P * A * P) =
    P * (A.transpose * doubledRealForm (Matrix.diagonal ε) * A * Matrix.J I ℝ) * P
  calc
    _ = P * (A.transpose * ((P * Matrix.J I ℝ * P) * A)) * P := by
      simp only [Matrix.transpose_mul, hP, Matrix.mul_assoc]
    _ = P * (A.transpose * ((K * Matrix.J I ℝ) * A)) * P := by rw [hform]
    _ = _ := by
      rw [Matrix.mul_assoc K (Matrix.J I ℝ) A, hAJ]
      simp only [Matrix.mul_assoc]
      rfl

/-- The actual signed realification preserves the standard real symplectic
form exactly when the original complex matrix preserves its Hermitian signature. -/
theorem signedComplexRealification_symplectic_iff (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (X : C) :
    signedComplexRealification ε hε X ∈ Matrix.symplecticGroup I ℝ ↔
      star X * (Matrix.diagonal ε).map (algebraMap ℝ ℂ) * X =
        (Matrix.diagonal ε).map (algebraMap ℝ ℂ) := by
  have hJ : signatureConjugation ε hε
      (doubledRealForm (Matrix.diagonal ε) * Matrix.J I ℝ) = Matrix.J I ℝ := by
    rw [← signatureSwitch_form]
    exact signatureConjugation_involutive ε hε (Matrix.J I ℝ)
  rw [SymplecticGroup.mem_iff', signed_symplectic_form_identity]
  calc
    _ ↔ signatureConjugation ε hε
        (((complexMatrixRealification X).transpose * doubledRealForm (Matrix.diagonal ε) *
          complexMatrixRealification X) * Matrix.J I ℝ) =
      signatureConjugation ε hε (doubledRealForm (Matrix.diagonal ε) * Matrix.J I ℝ) := by rw [hJ]
    _ ↔ (complexMatrixRealification X).transpose * doubledRealForm (Matrix.diagonal ε) *
        complexMatrixRealification X * Matrix.J I ℝ =
      doubledRealForm (Matrix.diagonal ε) * Matrix.J I ℝ :=
        (signatureConjugation ε hε).injective.eq_iff
    _ ↔ (complexMatrixRealification X).transpose * doubledRealForm (Matrix.diagonal ε) *
        complexMatrixRealification X = doubledRealForm (Matrix.diagonal ε) :=
      mul_J_injective.eq_iff
    _ ↔ _ := realification_preserves_form_iff (Matrix.diagonal ε) X

/-- The defining matrix commutes with the actual signed compact rotation. -/
theorem signedComplexRealification_commute (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (X : C) :
    Commute (signedComplexRealification ε hε X) (signedSymplecticRotation ε) := by
  have h := (complexMatrixRealification_commute_J X).map
    (signatureConjugation ε hε).toMonoidHom
  change Commute (signatureConjugation ε hε (complexMatrixRealification X))
    (signatureConjugation ε hε (Matrix.J I ℝ)) at h
  change Commute (signatureSwitch ε * complexMatrixRealification X * signatureSwitch ε)
    (signedSymplecticRotation ε)
  simpa only [signatureConjugation_apply, signatureSwitch_J] using h

/-- Every real matrix commuting with the original signed rotation has
unique complex defining coordinates in the prescribed realification. -/
theorem exists_signedComplexRealification (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (M₀ : M)
    (hM : Commute M₀ (signedSymplecticRotation ε)) :
    ∃ X : C, signedComplexRealification ε hε X = M₀ := by
  let e := signatureConjugation ε hε
  have heJ : e (signedSymplecticRotation ε) = Matrix.J I ℝ := by
    rw [← signatureSwitch_J]
    exact signatureConjugation_involutive ε hε (Matrix.J I ℝ)
  have hc := hM.map e.toAlgHom.toMonoidHom
  change Commute (e M₀) (e (signedSymplecticRotation ε)) at hc
  rw [heJ] at hc
  obtain ⟨X, hX⟩ := exists_realification_of_commute_J (e M₀) hc
  refine ⟨X, ?_⟩
  change e (complexMatrixRealification X) = M₀
  rw [hX]
  exact signatureConjugation_involutive ε hε M₀

end ClassicalFPP.SectionFour
