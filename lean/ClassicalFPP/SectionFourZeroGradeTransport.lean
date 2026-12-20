import ClassicalFPP.SectionFourZeroLeviHarishChandra
import ClassicalFPP.SectionFourZeroGradePair

/-! Harish--Chandra transport for an actual restricted grading equal to zero. -/

noncomputable section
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
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable {n : ℕ} (c : Fin n → ℝ) (hc : c = 0)
local notation "P" => (originalSymplecticCartanPair n).algebraicPair
local notation "L" => originalGradedLeviPair n c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

theorem zeroGradeModule_harishChandra (Y : PairModule.{0} (L)) (hY : Y.IsHarishChandra) :
    (zeroGradeModule c hc Y).IsHarishChandra :=
  pairCoordinateTransport_harishChandra (L) (P) (zeroGradeCoordinateEquiv c hc)
    (zeroGradeLieEquiv c hc) (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y hY

/-- The actual zero factor as a Harish--Chandra module on its unchanged vector space. -/
def zeroGradeHCModule (Y : PairModule.{0} (L)) (hY : Y.IsHarishChandra) :
    HCModule (originalSymplecticCartanPair n) Y.V :=
  (harishChandraOfCoordinateTransport (originalSymplecticCartanPair n) (L)
    (zeroGradeCoordinateEquiv c hc).toBialgHom (zeroGradeLieEquiv c hc).toLieHom
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) Y (zeroGradeModule_harishChandra c hc Y hY)).val

theorem zeroGradeHCModule_irreducible (Y : PairModule.{0} (L))
    (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    (zeroGradeHCModule c hc Y hY).IsIrreducible :=
  (harishChandraOfCoordinateTransport (originalSymplecticCartanPair n) (L)
    (zeroGradeCoordinateEquiv c hc).toBialgHom (zeroGradeLieEquiv c hc).toLieHom
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) Y (zeroGradeModule_harishChandra c hc Y hY)).property
      (zeroGradeModule_irreducible c hc Y hI)

theorem zeroGradeHCModule_compactAction (Y : PairModule.{0} (L)) (hY : Y.IsHarishChandra) :
    (zeroGradeHCModule c hc Y hY).compactAction =
      corestrictRationalComodule (zeroGradeCoordinateEquiv c hc).toBialgHom.toCoalgHom Y.coaction :=
  harishChandraOfCoordinateTransport_compactAction (originalSymplecticCartanPair n) (L)
    (zeroGradeCoordinateEquiv c hc).toBialgHom (zeroGradeLieEquiv c hc).toLieHom
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) Y (zeroGradeModule_harishChandra c hc Y hY)

theorem zeroGradeHCModule_lieAction (Y : PairModule.{0} (L)) (hY : Y.IsHarishChandra) :
    (zeroGradeHCModule c hc Y hY).lieAction = Y.action.comp (zeroGradeLieEquiv c hc).toLieHom :=
  harishChandraOfCoordinateTransport_lieAction (originalSymplecticCartanPair n) (L)
    (zeroGradeCoordinateEquiv c hc).toBialgHom (zeroGradeLieEquiv c hc).toLieHom
    (zeroGradePair_inclusion c hc) (zeroGradePair_adjoint c hc)
    (compactCoordinateAlgebraicPointsSeparate n) Y (zeroGradeModule_harishChandra c hc Y hY)

end ClassicalFPP.SectionFour
