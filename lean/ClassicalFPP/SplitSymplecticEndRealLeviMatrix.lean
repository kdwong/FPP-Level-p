import ClassicalFPP.SplitSymplecticEndRealLeviCoordinates

/-! Matrix coordinates for the original lower-rank Levi projection. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (m : ℕ)

/-- Inclusion of the coordinates away from the distinguished symplectic pair. -/
def realEndResidualIndex :
    (Fin m ⊕ Fin m) → (Fin (m + 1) ⊕ Fin (m + 1)) :=
  Sum.map Fin.succ Fin.succ

/-- On the lower-rank coordinate space, the quotient action is obtained by
first acting on the original space and then deleting the distinguished pair. -/
theorem realLeviLowerAction_apply_coordinates
    (p : realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (v : (Fin m ⊕ Fin m) → ℝ) :
    realLeviLowerAction m p v =
      realLowerCoordinates m (p.val.val *ᵥ realLowerVector m v) := by
  rw [realLeviLowerAction_apply, realLeviLowerEquiv_symm_apply]
  rfl

/-- The lower-rank Levi action is the residual submatrix of the original
parabolic matrix. -/
theorem realLeviLowerAction_eq_submatrix
    (p : realLineParabolic (m + 1) (0 : Fin (m + 1))) :
    LinearMap.toMatrix' (realLeviLowerAction m p) =
      p.val.val.submatrix (realEndResidualIndex m) (realEndResidualIndex m) := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix'_apply]
  rw [realLeviLowerAction_apply_coordinates]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [realEndResidualIndex, realLowerCoordinates, realLowerVector,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply,
      Fin.sum_univ_succ, Fintype.sum_sum_type]

/-- The original lower-rank group projection is the residual submatrix. -/
theorem realLeviLowerGroupHom_matrix
    (p : realLineParabolic (m + 1) (0 : Fin (m + 1))) :
    (realLeviLowerGroupHom m p).val =
      p.val.val.submatrix (realEndResidualIndex m) (realEndResidualIndex m) := by
  exact realLeviLowerAction_eq_submatrix m p

/-- Each entry of the lower-rank Levi matrix is an entry of the original
parabolic matrix at the corresponding residual coordinates. -/
theorem realLeviLowerGroupHom_entry
    (p : realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (i j : Fin m ⊕ Fin m) :
    (realLeviLowerGroupHom m p).val i j =
      p.val.val (realEndResidualIndex m i) (realEndResidualIndex m j) := by
  rw [realLeviLowerGroupHom_matrix]
  rfl

/-- Entrywise differentiation of the original parabolic curve restricts to
entrywise differentiation of its complementary Levi matrix. -/
theorem realLeviLowerGroupHom_entry_hasDerivAt
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0)
    (i j : Fin m ⊕ Fin m) :
    HasDerivAt (fun t : ℝ ↦ (realLeviLowerGroupHom m (p t)).val i j)
      (Y (realEndResidualIndex m i) (realEndResidualIndex m j)) 0 := by
  have he : (fun t : ℝ ↦ (realLeviLowerGroupHom m (p t)).val i j) =
      (fun t : ℝ ↦ (p t).val.val (realEndResidualIndex m i) (realEndResidualIndex m j)) := by
    funext t
    exact realLeviLowerGroupHom_entry m (p t) i j
  rw [he]
  exact hY _ _

/-- The derivative of the active-line character is the distinguished
diagonal entry of the original matrix derivative. -/
theorem realLineScalar_hasDerivAt_of_entries
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0) :
    HasDerivAt (fun t : ℝ ↦ realLineScalar (m + 1) (0 : Fin (m + 1)) (p t))
      (Y (Sum.inl 0) (Sum.inl 0)) 0 := by
  exact hY _ _

end ClassicalFPP.SplitSymplecticEnd
