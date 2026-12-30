import AlgebraicFPP.InductionStageCohomology
import AlgebraicFPP.InductionStageTwist
import AlgebraicFPP.Symplectic.BlockCoordinateProjection
import AlgebraicFPP.Symplectic.SeriesQuotient

/-! Realization of the labelled ordinary unitary series by relative induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- Relative induction in the ordinary unitary block coordinates. -/
def stage : InductionStage P B where
  parabolic := Q.parabolic
  ambientPair := Q.ambientPair
  compact := Q.compactRestriction
  parabolicPair := Q.parabolicPair
  parabolic_inclusion := Q.parabolic_inclusion.1
  parabolic_adjoint := Q.parabolic_inclusion.2

theorem stage_induces (Z : Representations.{0} Q.leviPair)
    (U : Representations.{0} Q.parabolicPair) (hU : Q.IsNormalizedInflation Z U) :
    Q.IsCohomologicallyInduced Z (Q.stage.induced d.inductionDegree U) :=
  ⟨U,Q.stage.coinduction.obj U,hU,Q.stage.isCoinduced U,
    Q.stage.derived_spec (Q.stage.coinduction.obj U) d.inductionDegree⟩

/-- Selection in the actual block series from a subquotient
in the prescribed cohomological degree. -/
theorem in_series (Z : Representations.{0} Q.leviPair)
    (U : Representations.{0} Q.parabolicPair) (X : Representations.{0} P)
    (hZ : Q.IsPrincipalSeries Z) (hU : Q.IsNormalizedInflation Z U)
    (hs : Representations.IsSubquotient X (Q.stage.induced d.inductionDegree U)) :
    C.InInducedSeries d X := by
  have h : C.FullSeries d (Q.stage.induced d.inductionDegree U) :=
    ⟨B,D,inferInstance,inferInstance,inferInstance,inferInstance,Q,Z,hZ,Q.stage_induces Z U hU⟩
  exact h.constituent hs

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
