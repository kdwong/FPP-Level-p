import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! A positive real bilinear form on a finite-dimensional real vector space. -/

noncomputable section
open scoped BigOperators

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The Euclidean form in a chosen finite basis of a real vector space. -/
def finiteRealCoordinateForm : LinearMap.BilinForm ℝ V :=
  ∑ i : Fin (Module.finrank ℝ V),
    ((Module.finBasis ℝ V).coord i).smulRight
      ((Module.finBasis ℝ V).coord i)

theorem finiteRealCoordinateForm_apply (x y : V) :
    finiteRealCoordinateForm x y =
      ∑ i : Fin (Module.finrank ℝ V),
        (Module.finBasis ℝ V).coord i x * (Module.finBasis ℝ V).coord i y := by
  simp [finiteRealCoordinateForm]

theorem finiteRealCoordinateForm_symmetric :
    (finiteRealCoordinateForm (V := V)).IsSymm := by
  refine ⟨?_⟩
  intro x y
  rw [finiteRealCoordinateForm_apply, finiteRealCoordinateForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem finiteRealCoordinateForm_positive (x : V) (hx : x ≠ 0) :
    0 < finiteRealCoordinateForm x x := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (Module.finrank ℝ V),
      (Module.finBasis ℝ V).coord i x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx ((Module.finBasis ℝ V).forall_coord_eq_zero_iff.mp h)
  rw [finiteRealCoordinateForm_apply]
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

end ClassicalFPP
