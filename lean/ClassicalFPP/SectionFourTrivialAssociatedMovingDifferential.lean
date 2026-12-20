import ClassicalFPP.SectionFourTrivialAssociatedParameters
import ClassicalFPP.SectionFourTrivialDirection

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

include hd he in
/-- At every associated flag, the prescribed parameter variation
equals the determinant differential on the moving axes. -/
theorem lemma47AssociatedDeterminantParameters_moving_differential
    (y : Fin n → ℝ) (hpart : ∀ i j : Ax, w y i = w y j ↔ w x i = w x j)
    (t : J → ℂ) (v : ℂ) (Y : q y) :
    (lemma47AssociatedDeterminantParameters e y (plateauTrivialLineParameters S t v)).differential Y -
      (lemma47AssociatedDeterminantParameters e y t).differential Y =
        v * zeroMovingLineEvaluation E Y.val := by
  rw [lemma47AssociatedDeterminantParameters_differential e d y _ Y hpart,
    lemma47AssociatedDeterminantParameters_differential e d y t Y hpart,
    ← Finset.sum_sub_distrib]
  simp only [plateauTrivialLineParameters, Fintype.sum_sum_type, add_mul, add_sub_cancel_left,
    zero_mul, Finset.sum_const_zero, zero_add]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ S) = S by ext i; simp, ← Finset.mul_sum]
  congr 1
  change _ = ∑ i ∈ E, (symplecticComplexification Y.val).val (.inl i) (.inl i)
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  let F := lemma47PositiveSplitFibreEquiv I e d hd he (.inr (.inr i))
  rw [← F.sum_comp, Fin.sum_univ_one]
  rfl

end ClassicalFPP.SectionFour
