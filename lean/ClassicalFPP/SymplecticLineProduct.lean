import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Matrix.Block

/-! Independent rank-one symplectic actions on labelled coordinate lines. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP

variable (I : Type*)

/-- The linewise ordering of the two symplectic coordinates. -/
def symplecticLineIndices : ((Fin 1 ⊕ Fin 1) × I) ≃ I ⊕ I where
  toFun
    | (.inl _, i) => .inl i
    | (.inr _, i) => .inr i
  invFun
    | .inl i => (.inl 0, i)
    | .inr i => (.inr 0, i)
  left_inv := by
    rintro ⟨j, i⟩
    cases j with
    | inl j => have h : j = 0 := Subsingleton.elim _ _; subst j; rfl
    | inr j => have h : j = 0 := Subsingleton.elim _ _; subst j; rfl
  right_inv := by rintro (i | i) <;> rfl

variable [Fintype I] [DecidableEq I] (R : Type*) [CommRing R]
local notation "E" => Matrix.reindexRingEquiv R (symplecticLineIndices I)

theorem symplecticLineIndices_form :
    (E) (Matrix.blockDiagonal (fun _ : I ↦ Matrix.J (Fin 1) R)) = Matrix.J I R := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, symplecticLineIndices,
      Matrix.blockDiagonal_apply, Matrix.J, Matrix.one_apply, hij]

/-- The independent symplectic line actions in the original paired
coordinate order. -/
def symplecticLineProductMatrix (g : I → Matrix.symplecticGroup (Fin 1) R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  (E) (Matrix.blockDiagonal (fun i ↦ (g i).val))

theorem symplecticLineProductMatrix_mem (g : I → Matrix.symplecticGroup (Fin 1) R) :
    symplecticLineProductMatrix I R g ∈ Matrix.symplecticGroup I R := by
  have hf : (Matrix.blockDiagonal (fun i ↦ (g i).val)) *
      (Matrix.blockDiagonal (fun _ : I ↦ Matrix.J (Fin 1) R)) *
        (Matrix.blockDiagonal (fun i ↦ (g i).val)).transpose =
      Matrix.blockDiagonal (fun _ : I ↦ Matrix.J (Fin 1) R) := by
    rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext i
    exact SymplecticGroup.mem_iff.mp (g i).property
  apply SymplecticGroup.mem_iff.mpr
  have ht (A : Matrix ((Fin 1 ⊕ Fin 1) × I) ((Fin 1 ⊕ Fin 1) × I) R) :
      (E) A.transpose = ((E) A).transpose := (Matrix.transpose_reindex _ _ _).symm
  have h := congrArg E hf
  simpa only [map_mul, ht, symplecticLineIndices_form, symplecticLineProductMatrix] using h

/-- The faithful product of all rank-one symplectic factors, including
the empty family. -/
def symplecticLineProduct : (I → Matrix.symplecticGroup (Fin 1) R) →*
    Matrix.symplecticGroup I R where
  toFun g := ⟨symplecticLineProductMatrix I R g, symplecticLineProductMatrix_mem I R g⟩
  map_one' := by
    apply Subtype.ext
    change (E) (Matrix.blockDiagonal (fun _ : I ↦ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R))) = 1
    exact (congrArg E (Matrix.blockDiagonal_one
      (o := I) (m := Fin 1 ⊕ Fin 1) (α := R))).trans (map_one E)
  map_mul' g h := by
    apply Subtype.ext
    change (E) (Matrix.blockDiagonal (fun i ↦ (g i).val * (h i).val)) =
      (E) (Matrix.blockDiagonal (fun i ↦ (g i).val)) *
        (E) (Matrix.blockDiagonal (fun i ↦ (h i).val))
    rw [Matrix.blockDiagonal_mul, map_mul]

theorem symplecticLineProduct_injective :
    Function.Injective (symplecticLineProduct I R) := by
  intro g h he
  have hm := (E).injective (congrArg Subtype.val he)
  have hb := congrArg Matrix.blockDiag hm
  simp only [Matrix.blockDiag_blockDiagonal] at hb
  funext i
  exact Subtype.ext (congrFun hb i)

end ClassicalFPP
