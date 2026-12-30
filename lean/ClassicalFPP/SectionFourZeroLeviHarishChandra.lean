import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourZeroLeviPair
import ClassicalFPP.SectionFourPairCoordinateHarishChandra

/-! Harish--Chandra finiteness for the actual residual symplectic module. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "L" => originalGradedLeviPair n (0 : Fin n → ℝ)

/-- The Harish--Chandra property of the given residual factor holds on
the original lower-rank symplectic pair. -/
theorem originalZeroLeviModule_harishChandra
    (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    (originalZeroLeviModule n Y).IsHarishChandra :=
  pairCoordinateTransport_harishChandra (L) (P)
    (compactConstantLevelOriginalEquiv n 0).symm (originalZeroLeviLieEquiv n).symm
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y hY

/-- The zero factor, with its original actions, belongs to the full
subcategory of algebraic Harish–Chandra modules. -/
abbrev originalZeroLeviObject (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    HC.{0} (splitSymplecticPresentation n).pair :=
  ⟨originalZeroLeviModule n Y,
    (originalZeroLeviModule n Y).isHC_iff.mpr (originalZeroLeviModule_harishChandra n Y hY)⟩

theorem originalZeroLeviObject_irreducible
    (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    (ABPTV.inCoordinates («P» := (P)) (splitSymplecticPresentation n)
      (originalZeroLeviObject n Y hY)).IsIrreducible :=
  originalZeroLeviModule_irreducible n Y hI

end ClassicalFPP.SectionFour
