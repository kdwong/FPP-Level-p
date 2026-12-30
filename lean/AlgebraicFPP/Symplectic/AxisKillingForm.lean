import ClassicalFPP.SymplecticFiniteDiagonalKilling

/-! Killing pairings of the coordinate axes for a symplectic complexification. -/

noncomputable section
open LieAlgebra Matrix ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [LinearOrder I]
local notation "κ" => killingForm ℂ (LieAlgebra.Symplectic.sp I ℂ)

/-- The diagonal basis is orthogonal, with one common square length. -/
theorem symplecticAxisPairing (i j k : I) :
    κ (symplecticLevi (diagonal (Pi.single i 1))) (symplecticLevi (diagonal (Pi.single j 1))) =
    if i = j then κ (symplecticLevi (diagonal (Pi.single k 1)))
      (symplecticLevi (diagonal (Pi.single k 1))) else 0 := by
  have hk : symplecticAxisCoroot k = symplecticLevi (diagonal (Pi.single k 1)) := by
    unfold symplecticAxisCoroot
    congr 1
    ext x y
    by_cases h : x = y
    · subst y
      by_cases e : x = k
      · subst x
        simp [single,Pi.single_apply]
      simp [single,Pi.single_apply,e,Ne.symm e]
    by_cases e : x = k
    · subst x
      simp [single,diagonal_apply,h,Ne.symm h]
    simp [single,diagonal_apply,h,e,Ne.symm e]
  rw [killingForm_symplecticDiagonal_finite _ _ k, hk, Finset.sum_eq_single j]
  · by_cases h : i = j
    · subst j
      simp [symplecticLevi,symplecticLeviMatrix]
    simp [symplecticLevi,symplecticLeviMatrix,h,Pi.single_eq_of_ne (Ne.symm h)]
  · exact fun x _ h ↦ by rw [Pi.single_eq_of_ne h, mul_zero]
  simp

end ClassicalFPP
