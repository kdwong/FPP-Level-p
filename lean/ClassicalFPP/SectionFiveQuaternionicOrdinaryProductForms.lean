import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalHermitian
import ClassicalFPP.SectionFiveQuaternionicOrdinaryComplexLeviProduct
import Mathlib.Tactic.FinCases

/-! The exact defining matrices and Hermitian form in the Section 4 Levi product coordinates. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "P" => Σ _ : Fin s, Fin 1 ⊕ Fin 1
local notation "T" => Fin m ⊕ P
local notation "B" => (Fin m ⊕ Fin m) ⊕ (P ⊕ P)
local notation "e" => quaternionicOrdinaryCanonicalPositiveIndices s m
local notation "E" => quaternionicCompactBlockCoordinatesRing (Fin m) P ℂ
local notation "I" => fun _ : Fin s ↦ Fin 1 ⊕ Fin 1

/-- The full original defining matrix expressed in the residual and
signed line blocks of the general Section 4 Levi theorem. -/
def quaternionicOrdinaryProductBlockCoordinates :
    Matrix (O ⊕ O) (O ⊕ O) ℂ ≃ₐ[ℂ] Matrix B B ℂ :=
  (quaternionicOrdinaryComplexMatrixCoordinates s m).trans (E)

/-- The Hermitian form in the Levi product coordinates: identity on
the residual factor and the paired quaternionic form on each line. -/
def quaternionicOrdinaryProductSignatureForm : Matrix B B ℂ :=
  let J := Matrix.blockDiagonal' (fun _ : Fin s ↦ Matrix.J (Fin 1) ℂ)
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 0 J (-J) 0)

/-- Relabelling the canonical signature form gives precisely the
residual identity and independent quaternionic line forms. -/
theorem quaternionicOrdinaryProductSignatureForm_coordinates :
    (E) (symplecticCoordinateReindex (e).symm
      (quaternionicOrdinaryCanonicalSignatureForm s m)) =
        quaternionicOrdinaryProductSignatureForm s m := by
  classical
  ext ((z | z) | (⟨i, u⟩ | ⟨i, u⟩)) ((w | w) | (⟨j, v⟩ | ⟨j, v⟩)) <;>
    simp [quaternionicCompactBlockCoordinatesRing, symplecticCoordinateReindex,
      quaternionicOrdinaryCanonicalPositiveIndices, symplecticLineIndices,
      quaternionicOrdinaryCanonicalSignatureForm, quaternionicOrdinaryProductSignatureForm,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, Matrix.J, Matrix.one_apply, Matrix.blockDiagonal']
  all_goals
    rcases u with u | u <;> rcases v with v | v <;>
      fin_cases u <;> fin_cases v <;> by_cases hij : i = j <;>
        simp [Matrix.one_apply, hij]

/-- The product equivalence uses exactly the residual defining matrix,
the positive line matrices, and their inverse transposes. -/
theorem quaternionicOrdinaryComplexLeviProductEquiv_matrix
    (d : Fin s → ℝ) (hd : ∀ i, 0 < d i) (hinj : Function.Injective d)
    (A : Matrix.symplecticGroup (Fin m) ℂ)
    (g : ∀ _ : Fin s, Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℂ) :
    quaternionicOrdinaryProductBlockCoordinates s m
      (quaternionicOrdinaryComplexLeviProductEquiv s m d hd hinj (A, g)).val.val =
        Matrix.fromBlocks A.val 0 0 (Matrix.fromBlocks
          (Matrix.blockDiagonal' (fun i ↦ (g i).val)) 0 0
            (Matrix.blockDiagonal' (fun i ↦ ((g i)⁻¹).val.transpose))) := by
  let Q := quaternionicOrdinaryComplexGroupCoordinates s m
  change (E) ((Q) ((Q).symm
    (SectionFour.lemma47SplitLeviEquiv (Z := Fin m) (S := ℂ) I d hd hinj (A, g)).val)).val = _
  rw [Q.apply_symm_apply]
  exact SectionFour.lemma47SplitLeviEquiv_matrix I d hd hinj A g

end ClassicalFPP.SectionFive
