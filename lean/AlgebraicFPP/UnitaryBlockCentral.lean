import AlgebraicFPP.UnitaryCompactProjection
import AlgebraicFPP.UnitaryCentralReduction
import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.ConnectedAdjointSplitting
import AlgebraicFPP.AdjointSplittingTransport

/-! Central reduction in each labelled summand of the unitary Levi. -/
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

open UnitarySection PolarRestriction ABPTV

variable {J : Type} [Fintype J] {x : ℝ} (e : J ≃ {i // blockHeight d i = x})

include Q in
/-- The compact part of any one of the inducing summands acts
completely reducibly on its enveloping algebra. -/
theorem block_splitting [ι : DecidableEq J] :
    AdjointSplits (UnitarySection.compact (fun j ↦ UnitarySection.row p q (e j).val)).incl := by
  have hi : ι = fun i j ↦ Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst ι
  letI : FiniteDimensional ℂ g :=
    FiniteDimensional.of_injective C.lie.toLinearEquiv.toLinearMap C.lie.injective
  exact (adjoint_splits Q.leviPair Q.connected).project
    (Q.blockRealization.project e) (Q.blockRealization.inclusion e)
    (Q.blockRealization.project_inclusion e) _ (Q.compact_project e)

include Q in
theorem block_central [DecidableEq J] (ζ : UnitarySection.compact (fun j ↦ UnitarySection.row p q (e j).val) → ℂ) :
    CentralModuloCharacter (UnitarySection.compact (fun j ↦ UnitarySection.row p q (e j).val)).incl ζ :=
  central_modulo _ (Q.block_splitting e) ζ

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
