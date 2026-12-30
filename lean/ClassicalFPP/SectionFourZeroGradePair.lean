import ClassicalFPP.SectionFourZeroLeviPair

/-! The original pair at an actual restricted grading equal to zero. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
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
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "L" => originalGradedLeviPair n c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The compact equivalence for the actual zero restricted grading. -/
def zeroGradeCoordinateEquiv :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) := by
  subst c
  exact (compactConstantLevelOriginalEquiv n 0).symm

/-- The inverse original inclusion for the actual zero restricted grading. -/
def zeroGradeLieEquiv : g ≃ₗ⁅ℂ⁆ originalGradedLevi n c := by
  subst c
  exact (originalZeroLeviLieEquiv n).symm

theorem zeroGradePair_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) :
    zeroGradeLieEquiv c hc ((P).inclusion D) =
      (L).inclusion (coordinateTangentMap (zeroGradeCoordinateEquiv c hc).toBialgHom D) := by
  subst c
  exact originalZeroLeviPair_inverse_inclusion n D

theorem zeroGradePair_adjoint
    (k : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ) (x : g) :
    zeroGradeLieEquiv c hc (atPoint k (P).adjoint x) =
      atPoint (k.comp (zeroGradeCoordinateEquiv c hc).toBialgHom.toAlgHom)
        (L).adjoint (zeroGradeLieEquiv c hc x) := by
  subst c
  exact originalZeroLeviPair_inverse_adjoint n k x

/-- The actual zero-content factor on the original symplectic pair,
with its original vector space retained definitionally. -/
@[instance_reducible] def zeroGradeModule (Y : Representations.{0} (L)) : Representations.{0} (P) :=
  pairCoordinateTransport (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y

theorem zeroGradeModule_irreducible (Y : Representations.{0} (L)) (hY : Y.IsIrreducible) :
    (zeroGradeModule c hc Y).IsIrreducible :=
  pairCoordinateTransport_irreducible (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y hY
    (zeroGradeCoordinateEquiv c hc).injective (zeroGradeLieEquiv c hc).surjective

end ClassicalFPP.SectionFour
