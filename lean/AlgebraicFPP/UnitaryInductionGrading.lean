import AlgebraicFPP.UnitaryBlockDiagonal
import AlgebraicFPP.UnitaryBlockHeight
import AlgebraicFPP.UnitaryPrincipalScalar
import AlgebraicFPP.InductionMatrixGrading

/-! The negative grading of normalized unitary block induction. -/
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

/-- The grading by block indices has strictly negative weights on
the opposite radical and acts by a scalar on the normalized inducing
module. Neither a regular parameter nor simplicity of the principal
series is required. -/
theorem normalized_grading (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hZ : Q.IsPrincipalSeries Z) (hU : Q.IsNormalizedInflation Z U) :
    ∃ a : Q.stage.NegativeGrading, a.Scalar U := by
  obtain ⟨D₀,hd⟩ := Q.block_diagonal (fun i ↦ (blockHeight d i : ℂ))
  let H : Q.borel := ⟨Q.ambientPair.inclusion D₀,Q.height_borel _ hd⟩
  let L := LieSubalgebra.inclusion Q.borel_le H
  let z := LieSubalgebra.inclusion Q.levi_le L
  obtain ⟨t,ht⟩ := Q.principal_scalar hc Z hZ H (Q.height_central L hd)
  have hp (x : g) :
      x ∈ Q.stage.parabolic ↔ ∀ i j, blockHeight d i < blockHeight d j → C.lie x i j = 0 := by
    simp only [height_le]
    exact Q.parabolic_entries x
  let a := Q.stage.matrixGrading C.lie (blockHeight d) hp z hd D₀ rfl
  obtain ⟨e,he,_⟩ := hU
  refine ⟨a,t + LinearMap.trace ℂ Q.radical (Q.radicalAction z),?_⟩
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change U.action z (e w) = _
  have hπ : Q.projection z = L := Q.projection_levi L
  rw [he,hπ,show Z.action L w = t • w from ht w,map_add,map_smul,map_smul,add_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
