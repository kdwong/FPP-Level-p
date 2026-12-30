import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section

open Matrix

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The end coordinate has zero off-diagonal entries in the indicated
submatrix of a block diagonal matrix. -/
theorem matrixEndAxis_of_blockDiagonal
    {n m : ℕ} {J : Type} [DecidableEq J] {I : J → Type}
    (Y : Matrix (Fin n) (Fin n) ℂ) (e : Fin m ⊕ Sigma I → Fin n)
    (a : Fin (m + 1) → Fin n) (C : Matrix (Fin m) (Fin m) ℂ)
    (D : ∀ l : J, Matrix (I l) (I l) ℂ) (l : J) (u : I l)
    (hY : Y.submatrix e e = Matrix.fromBlocks C 0 0 (Matrix.blockDiagonal' D))
    (hlast : a (Fin.last m) = e (.inr ⟨l,u⟩))
    (hcast : ∀ j : Fin m, a j.castSucc = e (.inl j))
    (hsquare : D l u u * D l u u = 1) :
    let X := Y.submatrix a a
    let i := Fin.last m
    (∀ j, j ≠ i → X i j = 0) ∧ (∀ j, j ≠ i → X j i = 0) ∧ X i i * X i i = 1 := by
  intro X i
  let M := Matrix.fromBlocks C 0 0 (Matrix.blockDiagonal' D)
  have entry (v w : Fin m ⊕ Sigma I) : Y (e v) (e w) = M v w := congrFun (congrFun hY v) w
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      change Y (a (Fin.last m)) (a j.castSucc) = 0
      rw [hlast, hcast]
      exact (entry (.inr ⟨l,u⟩) (.inl j)).trans rfl
  · intro j hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      change Y (a j.castSucc) (a (Fin.last m)) = 0
      rw [hlast, hcast]
      exact (entry (.inl j) (.inr ⟨l,u⟩)).trans rfl
  · have hdiag : X i i = D l u u := by
      change Y (a (Fin.last m)) (a (Fin.last m)) = _
      rw [hlast]
      refine (entry (.inr ⟨l,u⟩) (.inr ⟨l,u⟩)).trans ?_
      exact Matrix.blockDiagonal'_apply_eq D l u u
    rw [hdiag]
    exact hsquare

/-- The entry of an orthogonal matrix of size one has square one. -/
theorem orthogonalFinOne_entry_mul_self (D : Matrix (Fin 1) (Fin 1) ℂ)
    (hD : D ∈ Matrix.orthogonalGroup (Fin 1) ℂ) : D 0 0 * D 0 0 = 1 := by
  have ho := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD
  simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply_eq]
    using congrFun (congrFun ho 0) 0

end ClassicalFPP.SectionFour
