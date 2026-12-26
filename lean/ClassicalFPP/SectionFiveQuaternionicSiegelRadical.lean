import ClassicalFPP.SectionFourSymplecticGroupCharacter
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The noncompact part of the Siegel nilradical in signature coordinates. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour
open scoped BigOperators Kronecker

namespace ClassicalFPP.SectionFive

variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
local instance : LinearOrder (I ⊕ J) := inferInstanceAs (LinearOrder (I ⊕ₗ J))
local notation "R" => Matrix I J ℂ
local notation "D" => Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 (-1 : Matrix J J ℂ)

def siegelMixedSymmetric : R →ₗ[ℂ] symmetricMatrices (I ⊕ J) where
  toFun X := ⟨Matrix.fromBlocks 0 X X.transpose 0, by
    change (Matrix.fromBlocks 0 X X.transpose 0).transpose = _
    simp [Matrix.fromBlocks_transpose]⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.transpose_add, Matrix.fromBlocks_add])
  map_smul' c X := Subtype.ext (by simp [Matrix.transpose_smul, Matrix.fromBlocks_smul])

theorem siegelMixedSymmetric_injective : Function.Injective (siegelMixedSymmetric (I := I) (J := J)) := by
  intro X Y h
  exact congrArg (fun B : symmetricMatrices (I ⊕ J) ↦ B.val.toBlocks₁₂) h

theorem siegelMixedSymmetric_range (B : symmetricMatrices (I ⊕ J)) :
    B ∈ LinearMap.range siegelMixedSymmetric ↔ D * B.val * D = -B.val := by
  constructor
  · rintro ⟨X, rfl⟩
    simp [siegelMixedSymmetric, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  · intro h
    rw [← Matrix.fromBlocks_toBlocks B.val] at h
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, neg_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_inj] at h
    have h₁ : B.val.toBlocks₁₁ = 0 := by
      ext i j
      have hh := congrFun (congrFun h.1 i) j
      change B.val.toBlocks₁₁ i j = -B.val.toBlocks₁₁ i j at hh
      exact CharZero.eq_neg_self_iff.mp hh
    have h₂ : B.val.toBlocks₂₂ = 0 := by
      ext i j
      have hh := congrFun (congrFun h.2.2.2 i) j
      change B.val.toBlocks₂₂ i j = -B.val.toBlocks₂₂ i j at hh
      exact CharZero.eq_neg_self_iff.mp hh
    refine ⟨B.val.toBlocks₁₂, Subtype.ext ?_⟩
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · exact (congrFun (congrFun h₁ _) _).symm
    · rfl
    · exact B.property.apply _ _
    · exact (congrFun (congrFun h₂ _) _).symm

def siegelMixedAction (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Module.End ℂ R :=
  mulLeftLinearMap J ℂ A + mulRightLinearMap I ℂ B.transpose

def siegelMixedCongruence (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Module.End ℂ R :=
  (mulRightLinearMap I ℂ B.transpose).comp (mulLeftLinearMap J ℂ A)

theorem siegelMixedSymmetric_lie (A : Matrix I I ℂ) (B : Matrix J J ℂ) (X : R) :
    symmetricMatrixAction (Matrix.fromBlocks A 0 0 B) (siegelMixedSymmetric X) =
      siegelMixedSymmetric (siegelMixedAction A B X) := by
  apply Subtype.ext
  simp [siegelMixedSymmetric, siegelMixedAction, symmetricMatrixAction_val,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add,
    Matrix.transpose_add, Matrix.transpose_mul, add_comm]

theorem siegelMixedSymmetric_congruence (A : Matrix I I ℂ) (B : Matrix J J ℂ) (X : R) :
    symmetricCongruence (Matrix.fromBlocks A 0 0 B) (siegelMixedSymmetric X) =
      siegelMixedSymmetric (siegelMixedCongruence A B X) := by
  apply Subtype.ext
  simp [siegelMixedSymmetric, siegelMixedCongruence, symmetricCongruence_val,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.transpose_mul,
    Matrix.mul_assoc]

private theorem mixed_congruence_matrix (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    LinearMap.toMatrix (Matrix.stdBasis ℂ I J) (Matrix.stdBasis ℂ I J)
      (siegelMixedCongruence A B) = A ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have hr (X : R) : (Matrix.stdBasis ℂ I J).repr X (i, j) = X i j := by
    simp [Matrix.stdBasis]
  rw [LinearMap.toMatrix_apply, hr, Matrix.stdBasis_eq_single]
  simp [siegelMixedCongruence, Matrix.mul_apply, Matrix.single, ite_and]

theorem siegelMixedCongruence_det (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    LinearMap.det (siegelMixedCongruence A B) =
      A.det ^ Fintype.card J * B.det ^ Fintype.card I := by
  rw [← LinearMap.det_toMatrix (Matrix.stdBasis ℂ I J), mixed_congruence_matrix,
    Matrix.det_kronecker]

theorem siegelMixedAction_trace (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    LinearMap.trace ℂ R (siegelMixedAction A B) =
      (Fintype.card J : ℂ) * A.trace + (Fintype.card I : ℂ) * B.trace := by
  have he : siegelMixedAction A B = siegelMixedCongruence A 1 + siegelMixedCongruence 1 B := by
    ext X i j
    simp [siegelMixedAction, siegelMixedCongruence]
  rw [he, map_add]
  simp_rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ I J),
    mixed_congruence_matrix, Matrix.trace_kronecker, Matrix.trace_one]
  ring

/-- The actual upper nilpotent matrices in the negative signature eigenspace. -/
def siegelNoncompactRadical (I J : Type*) [Fintype I] [Fintype J]
    [LinearOrder I] [LinearOrder J] :
    Submodule ℂ (LieAlgebra.Symplectic.sp (I ⊕ J) ℂ) :=
  LinearMap.range (symplecticUpper.comp siegelMixedSymmetric)

theorem siegelNoncompactRadical_mem (Z : LieAlgebra.Symplectic.sp (I ⊕ J) ℂ) :
    Z ∈ siegelNoncompactRadical I J ↔ Z ∈ symplecticUpperSpace (I ⊕ J) ∧
      Matrix.fromBlocks D 0 0 D * Z.val * Matrix.fromBlocks D 0 0 D = -Z.val := by
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨⟨siegelMixedSymmetric X, rfl⟩, ?_⟩
    have h := (siegelMixedSymmetric_range (siegelMixedSymmetric X)).mp ⟨X, rfl⟩
    change Matrix.fromBlocks D 0 0 D * Matrix.fromBlocks 0 (siegelMixedSymmetric X).val 0 0 *
      Matrix.fromBlocks D 0 0 D = -Matrix.fromBlocks 0 (siegelMixedSymmetric X).val 0 0
    simpa only [Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_neg, neg_zero] using
      congrArg (fun B ↦ Matrix.fromBlocks (0 : Matrix (I ⊕ J) (I ⊕ J) ℂ) B 0 0) h
  · rintro ⟨⟨B, rfl⟩, h⟩
    change Matrix.fromBlocks D 0 0 D * Matrix.fromBlocks 0 B.val 0 0 *
      Matrix.fromBlocks D 0 0 D = -Matrix.fromBlocks 0 B.val 0 0 at h
    have hB := congrArg Matrix.toBlocks₁₂ h
    have he : D * B.val * D = -B.val := by
      simpa only [Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.fromBlocks_neg, Matrix.toBlocks_fromBlocks₁₂] using hB
    obtain ⟨X, hX⟩ := (siegelMixedSymmetric_range B).mpr he
    exact ⟨X, congrArg symplecticUpper hX⟩

def siegelNoncompactRadicalEquiv : R ≃ₗ[ℂ] siegelNoncompactRadical I J :=
  LinearEquiv.ofInjective (symplecticUpper.comp siegelMixedSymmetric)
    (symplecticUpper_injective.comp siegelMixedSymmetric_injective)

theorem siegelNoncompactRadical_lie (A : Matrix I I ℂ) (B : Matrix J J ℂ) (X : R) :
    ⁅symplecticLevi (Matrix.fromBlocks A 0 0 B),
      (siegelNoncompactRadicalEquiv X).val⁆ =
      (siegelNoncompactRadicalEquiv (siegelMixedAction A B X)).val := by
  change ⁅symplecticLevi _, symplecticUpper _⁆ = symplecticUpper _
  rw [symplecticUpper_lie, siegelMixedSymmetric_lie]

def siegelNoncompactAdjoint (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    Module.End ℂ (siegelNoncompactRadical I J) :=
  (LieAlgebra.ad ℂ _ (symplecticLevi (Matrix.fromBlocks A 0 0 B))).restrict (by
    rintro Z ⟨X, rfl⟩
    exact ⟨siegelMixedAction A B X, (siegelNoncompactRadical_lie A B X).symm⟩)

theorem siegelNoncompactAdjoint_trace (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    LinearMap.trace ℂ (siegelNoncompactRadical I J) (siegelNoncompactAdjoint A B) =
      (Fintype.card J : ℂ) * A.trace + (Fintype.card I : ℂ) * B.trace := by
  have he : siegelNoncompactAdjoint A B =
      (siegelNoncompactRadicalEquiv (I := I) (J := J)).conj (siegelMixedAction A B) := by
    apply LinearMap.ext
    intro Z
    obtain ⟨X, rfl⟩ := siegelNoncompactRadicalEquiv.surjective Z
    apply Subtype.ext
    change ⁅symplecticLevi (Matrix.fromBlocks A 0 0 B),
      (siegelNoncompactRadicalEquiv X).val⁆ = _
    simpa using siegelNoncompactRadical_lie A B X
  rw [he, LinearMap.trace_conj', siegelMixedAction_trace]

def siegelNoncompactCongruence (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    Module.End ℂ (siegelNoncompactRadical I J) :=
  siegelNoncompactRadicalEquiv.conj (siegelMixedCongruence A B)

theorem siegelNoncompactCongruence_matrix (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (g : Matrix.GeneralLinearGroup (I ⊕ J) ℂ) (hg : g.val = Matrix.fromBlocks A 0 0 B)
    (Z : siegelNoncompactRadical I J) :
    (siegelNoncompactCongruence A B Z).val.val =
      symplecticLeviGroupMatrix g * Z.val.val * symplecticLeviGroupMatrix g⁻¹ := by
  obtain ⟨X, rfl⟩ := siegelNoncompactRadicalEquiv.surjective Z
  change (siegelNoncompactRadicalEquiv (siegelMixedCongruence A B
    (siegelNoncompactRadicalEquiv.symm (siegelNoncompactRadicalEquiv X)))).val.val = _
  rw [LinearEquiv.symm_apply_apply]
  change (symplecticUpper (siegelMixedSymmetric (siegelMixedCongruence A B X))).val =
    symplecticLeviGroupMatrix g * (symplecticUpper (siegelMixedSymmetric X)).val *
      symplecticLeviGroupMatrix g⁻¹
  rw [symplecticUpper_group_conjugation, hg, siegelMixedSymmetric_congruence]

theorem siegelNoncompactCongruence_det (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    LinearMap.det (siegelNoncompactCongruence A B) =
      A.det ^ Fintype.card J * B.det ^ Fintype.card I := by
  rw [siegelNoncompactCongruence, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj, siegelMixedCongruence_det]

theorem siegel_folded_determinant_character {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) :
    LinearMap.det (siegelNoncompactCongruence A B) *
        LinearMap.det (symmetricCongruence A) * LinearMap.det (symmetricCongruence B) =
      (A.det * B.det) ^ (p + q + 1) := by
  rw [siegelNoncompactCongruence_det]
  simpa only [Fintype.card_fin] using folded_common_determinant_character A B

end ClassicalFPP.SectionFive
