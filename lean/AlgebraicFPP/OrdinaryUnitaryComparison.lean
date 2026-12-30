import AlgebraicFPP.UnitaryLieComparison
import AlgebraicFPP.UnitaryFactorSelection
import ClassicalFPP.UnitaryBlockCharacters

/-! Ordinary unitary comparison at a specified parameter and determinant differential. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
variable {B h : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation] {p q : ℕ}

/-- Comparison with an ordinary unitary representation at the
translated weight. The four requirements are the standard interpretation
of the block parameters, the unitary results of Section 3, multiplicity
one for the specified lowest type, and a nonzero Lie intertwiner. -/
def OrdinaryUnitaryComparison (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q) (u : ℝ)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (Y : Representations.{0} Q) : Prop :=
  ∃ (A g : Type) (_ : CommRing A) (_ : HopfAlgebra ℝ A) (_ : LieRing g)
    (_ : LieAlgebra ℂ g) (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (_ : P.Presentation)
    (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
    C.IsStandard ∧ F.ChainSigns ∧
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction ∧
    C.HasLieComparison f u d Y

end ClassicalFPP
