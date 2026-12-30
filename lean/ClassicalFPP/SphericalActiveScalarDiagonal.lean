import ClassicalFPP.SphericalActiveTotalProjection

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


/-- The diagonal matrix with scalar blocks of the indicated sizes. -/
def scalarBlocks (T : Type) [DecidableEq T] (a : I → ℂ) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  Matrix.diagonal fun j ↦ a j.1

theorem scalarBlocks_trace (a : I → ℂ) :
    Matrix.trace (scalarBlocks T a) = (Fintype.card T : ℂ) * ∑ j, a j := by
  rw [Matrix.trace,Fintype.sum_prod_type,Finset.mul_sum]
  simp [scalarBlocks]

theorem scalarBlocks_entry (a : I → ℂ) (j k : I) :
    entry (scalarBlocks T a) j k =
      if j = k then a j • (1 : Small) else 0 := by
  ext x y
  by_cases h : j = k
  · subst k
    simp [entry,scalarBlocks,Matrix.diagonal_apply,Matrix.one_apply]
  · simp [entry,scalarBlocks,Matrix.diagonal_apply,h]

theorem sum_diagonal (X : Full) :
    ∑ j, diagonal X j = Matrix.trace X / (Fintype.card T : ℂ) := by
  change (∑ j : I, (∑ t : T, X (j,t) (j,t)) / (Fintype.card T : ℂ)) = _
  rw [← Finset.sum_div, Matrix.trace, Fintype.sum_prod_type]
  rfl

theorem diagonal_scalarBlocks [Nonempty T] (a : I → ℂ) :
    diagonal (scalarBlocks T a) = a := by
  funext j
  change (∑ t : T, scalarBlocks T a (j,t) (j,t)) / (Fintype.card T : ℂ) = a j
  have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [scalarBlocks,hn,mul_div_cancel_left₀]

theorem one_fixed_of_permutation (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (s : Equiv.Perm I)
    (ha : ∀ j, e (axis T (s j)) = axis T j) : e 1 = 1 := by
  rw [axis_sum,map_sum,← Equiv.sum_comp s (fun j ↦ e (axis T j))]
  exact Finset.sum_congr rfl fun j _ ↦ ha j

/-- The normalized traces of the diagonal blocks transform by the same
permutation as the corresponding projections. -/
theorem diagonal_permutation [Nonempty T] (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (s : Equiv.Perm I) (ha : ∀ j, e (axis T (s j)) = axis T j) (X : Full) (j : I) :
    diagonal (e X) j = diagonal X (s j) := by
  rw [diagonal_trace,diagonal_trace,← ha j,trace_mul_fixed e (one_fixed_of_permutation e s ha)]

end ClassicalFPP.SectionNine.ActiveBlock
