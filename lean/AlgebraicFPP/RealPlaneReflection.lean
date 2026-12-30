import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineRealMatrices

/-! Reflection in the last orthogonal plane in isotropic coordinates. -/
noncomputable section
open scoped Classical TensorProduct
open Matrix
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.TypeBD

variable {m : ℕ}
local notation "E" => Fin 0 ⊕ Fin (m+1) ⊕ Fin (m+1)

/-- Negation of the final plane coordinate. -/
def lastSign : (Fin (m+1) → ℂ) ≃ₗ[ℂ] (Fin (m+1) → ℂ) where
  toFun x i := if i = Fin.last m then -x i else x i
  invFun x i := if i = Fin.last m then -x i else x i
  left_inv x := by funext i; by_cases h : i = Fin.last m <;> simp [h]
  right_inv x := by funext i; by_cases h : i = Fin.last m <;> simp [h]
  map_add' x y := by funext i; by_cases h : i = Fin.last m <;> simp [h,add_comm]
  map_smul' a x := by funext i; by_cases h : i = Fin.last m <;> simp [h]

theorem lastSign_apply (x : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    lastSign x i = if i = Fin.last m then -x i else x i := rfl

theorem lastSign_fixed {x : Fin (m+1) → ℂ} (h : x (Fin.last m) = 0) :
    lastSign x = x := by
  funext i
  rw [lastSign_apply]
  split
  next e => rw [e,h,neg_zero]
  · rfl

/-- Interchange the two isotropic lines in the last plane. -/
def lastPermutation : Equiv.Perm (E) :=
  Equiv.swap (.inr (.inl (Fin.last m))) (.inr (.inr (Fin.last m)))

theorem lastPermutation_opposite (i : E) :
    lastPermutation (opposite (odd := false) i) =
      opposite (odd := false) (lastPermutation i) := by
  rcases i with i|(i|i)
  · exact Fin.elim0 i
  all_goals by_cases h : i = Fin.last m <;>
    simp [lastPermutation,opposite,Equiv.swap_apply_def,h]

theorem lastPermutation_entries (x : Fin (m+1) → ℂ) (i : E) :
    entries (odd := false) x (lastPermutation i) = entries (odd := false) (lastSign x) i := by
  rcases i with i|(i|i)
  · exact Fin.elim0 i
  all_goals by_cases h : i = Fin.last m <;>
    simp [entries,lastPermutation,Equiv.swap_apply_def,lastSign_apply,h]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lastPermutation_unit (i j : E) :
    Matrix.reindexLieEquiv (lastPermutation (m := m)).symm
      (Matrix.single (lastPermutation i) (lastPermutation j) (1 : ℂ)) =
        Matrix.single i j 1 := by
  ext a b
  change Matrix.single (lastPermutation i) (lastPermutation j) (1 : ℂ)
    (lastPermutation a) (lastPermutation b) = Matrix.single i j 1 a b
  simp [Matrix.single_apply]

theorem lastPermutation_diag (x : Fin (m+1) → ℂ) :
    Matrix.reindexLieEquiv (lastPermutation (m := m)).symm
        (Matrix.diagonal (entries (odd := false) x)) =
      Matrix.diagonal (entries (odd := false) (lastSign x)) := by
  ext i j
  change Matrix.diagonal (entries (odd := false) x) (lastPermutation i) (lastPermutation j) = _
  simp [Matrix.diagonal_apply,lastPermutation_entries]

end ClassicalFPP.SectionNine.TypeBD
