import ClassicalFPP.SectionSixNonOddFullRoots

/-! Pairing the two unpaired directions of an odd-odd orthogonal Cartan. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (S L : Type*) [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

def complexPairSkew (u : S → ℂ) : Matrix (S ⊕ S) (S ⊕ S) ℂ :=
  Matrix.fromBlocks 0 (Matrix.diagonal u) (-Matrix.diagonal u) 0

def complexPairDiagonal (t : L → ℂ) : Matrix (L ⊕ L) (L ⊕ L) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal t) 0 0 (-Matrix.diagonal t)

theorem complexPairSkew_basis (u : S → ℂ) :
    complexPairSkew S u * compactPairBasis S =
      compactPairBasis S * complexPairDiagonal S (fun s ↦ Complex.I * u s) := by
  simp only [complexPairSkew, compactPairBasis, complexPairDiagonal,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  ext (i | i) (j | j) <;>
    simp [Matrix.fromBlocks, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] <;>
    split_ifs <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

def pairedSumOpposite : (S ⊕ S) ⊕ (L ⊕ L) → (S ⊕ S) ⊕ (L ⊕ L)
  | .inl (.inl s) => .inl (.inr s)
  | .inl (.inr s) => .inl (.inl s)
  | .inr (.inl l) => .inr (.inr l)
  | .inr (.inr l) => .inr (.inl l)

theorem pairedSumOpposite_involutive : Function.Involutive (pairedSumOpposite S L) := by
  rintro ((s | s) | (l | l)) <;> rfl

def pairedSumWeight {V : Type*} [AddCommGroup V] (s : S → V) (t : L → V) :
    (S ⊕ S) ⊕ (L ⊕ L) → V :=
  Sum.elim (Sum.elim s (-s)) (Sum.elim t (-t))

theorem pairedSumPairingMatrix :
    orthogonalPairingMatrix (pairedSumOpposite S L) =
      Matrix.fromBlocks (LieAlgebra.Orthogonal.JD S ℂ) 0 0 (LieAlgebra.Orthogonal.JD L ℂ) := by
  ext ((s | s) | (l | l)) ((s' | s') | (l' | l')) <;>
    simp [orthogonalPairingMatrix, pairedSumOpposite, LieAlgebra.Orthogonal.JD,
      Matrix.fromBlocks, Matrix.one_apply, eq_comm]

def pairedSumBasis : Matrix ((S ⊕ S) ⊕ (L ⊕ L)) ((S ⊕ S) ⊕ (L ⊕ L)) ℂ :=
  Matrix.fromBlocks (compactPairBasis S) 0 0 1

def pairedSumBasisInverse : Matrix ((S ⊕ S) ⊕ (L ⊕ L)) ((S ⊕ S) ⊕ (L ⊕ L)) ℂ :=
  Matrix.fromBlocks (compactPairBasisInverse S) 0 0 1

theorem pairedSumBasis_inverse_mul : pairedSumBasisInverse S L * pairedSumBasis S L = 1 := by
  simp [pairedSumBasisInverse, pairedSumBasis, Matrix.fromBlocks_multiply,
    compactPairBasis_inverse_mul, Matrix.fromBlocks_one]

theorem pairedSumBasis_mul_inverse : pairedSumBasis S L * pairedSumBasisInverse S L = 1 := by
  simp [pairedSumBasisInverse, pairedSumBasis, Matrix.fromBlocks_multiply,
    compactPairBasis_mul_inverse, Matrix.fromBlocks_one]

def pairedSumBasisInvertible : Invertible (pairedSumBasis S L) :=
  invertibleOfRightInverse _ _ (pairedSumBasis_mul_inverse S L)

theorem pairedSumBasis_congruence :
    (pairedSumBasis S L).transpose *
      orthogonalPairingMatrix (compactRowOpposite (S ⊕ S) L) * pairedSumBasis S L =
        orthogonalPairingMatrix (pairedSumOpposite S L) := by
  rw [compactRowPairingMatrix, pairedSumPairingMatrix]
  simp [pairedSumBasis, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    compactPairBasis_congruence]

def pairedSumLieEquiv :
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (compactRowOpposite (S ⊕ S) L)) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (pairedSumOpposite S L)) :=
  orthogonalFormCongruence _ _ (pairedSumBasis S L) (pairedSumBasisInvertible S L)
    (pairedSumBasis_congruence S L)

theorem pairedSumLieEquiv_val
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (compactRowOpposite (S ⊕ S) L))) :
    (pairedSumLieEquiv S L X).val = pairedSumBasisInverse S L * X.val * pairedSumBasis S L :=
  orthogonalFormCongruence_val_of_inverse _ _ _ (pairedSumBasisInvertible S L)
    (pairedSumBasis_congruence S L) _ (pairedSumBasis_inverse_mul S L) X

theorem pairedSumBasis_diagonalization (u : S → ℂ) (t : L → ℂ) :
    pairedSumBasisInverse S L * Matrix.fromBlocks (complexPairSkew S u) 0 0
      (complexPairDiagonal L t) * pairedSumBasis S L =
        Matrix.diagonal (pairedSumWeight S L (fun s ↦ Complex.I * u s) t) := by
  have hb : Matrix.fromBlocks (complexPairSkew S u) 0 0 (complexPairDiagonal L t) *
      pairedSumBasis S L = pairedSumBasis S L *
        Matrix.fromBlocks (complexPairDiagonal S (fun s ↦ Complex.I * u s)) 0 0
          (complexPairDiagonal L t) := by
    simp [pairedSumBasis, Matrix.fromBlocks_multiply, complexPairSkew_basis]
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, pairedSumBasis_inverse_mul, Matrix.one_mul]
  ext ((s | s) | (l | l)) ((s' | s') | (l' | l')) <;>
    simp [complexPairDiagonal, pairedSumWeight, Matrix.diagonal_apply, Matrix.fromBlocks]

def pairedSumPlaneEquiv : CompactRowIndex Empty (S ⊕ L) ≃ (S ⊕ S) ⊕ (L ⊕ L) where
  toFun
    | .inl z => nomatch z
    | .inr (.inl (.inl s)) => .inl (.inl s)
    | .inr (.inl (.inr l)) => .inr (.inl l)
    | .inr (.inr (.inl s)) => .inl (.inr s)
    | .inr (.inr (.inr l)) => .inr (.inr l)
  invFun
    | .inl (.inl s) => .inr (.inl (.inl s))
    | .inr (.inl l) => .inr (.inl (.inr l))
    | .inl (.inr s) => .inr (.inr (.inl s))
    | .inr (.inr l) => .inr (.inr (.inr l))
  left_inv := by rintro (z | (s | l) | (s | l)); exact isEmptyElim z; all_goals rfl
  right_inv := by rintro ((s | s) | (l | l)) <;> rfl

theorem pairedSum_root_differences {V : Type*} [AddCommGroup V] (s : S → V) (t : L → V) :
    pairedWeightDifferences (pairedSumOpposite S L) (pairedSumWeight S L s t) =
      compactRowCoordinateRoots Empty (Sum.elim s t) := by
  have he := pairedWeightDifferences_reindex (compactRowOpposite Empty (S ⊕ L))
    (pairedSumOpposite S L) (pairedSumPlaneEquiv S L)
    (by rintro (z | (s | l) | (s | l)); exact isEmptyElim z; all_goals rfl)
    (compactRowCartanWeight (Sum.elim s t)) (pairedSumWeight S L s t)
    (by rintro (z | (s | l) | (s | l)); exact isEmptyElim z; all_goals rfl)
  rw [← he]
  exact compactRow_matrix_root_differences (Sum.elim s t)

end ClassicalFPP.SectionSix
