import ClassicalFPP.SectionFourTrivialAssociatedParameters

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation:max "w" a:arg i:arg =>
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation:max "originalFlag" frame:arg grades:arg =>
  (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades)
/-- At the original chamber the determinant parameter is literally the
one of the given standard module. -/
theorem lemma47AssociatedDeterminantParameters_original (t : J → ℂ) :
    lemma47AssociatedDeterminantParameters e (originalFlag e g) t =
      lemma47SplitDeterminantParameters (originalFlag e g) g t := by
  have hgrade : lemma47AssociatedDeterminantGrades e (originalFlag e g) = g := by
    funext i
    exact prescribedSignedAxis_original_grade e g i
  exact congrArg (fun a ↦ lemma47SplitDeterminantParameters (originalFlag e g) a t) hgrade

end ClassicalFPP.SectionFour
