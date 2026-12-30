import AlgebraicFPP.CoinductionAlongEmbedding
import ClassicalFPP.SectionSixCanonicalInducingCoefficient

/-! Existence of the normalized unitary block series. -/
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

/-- The complete normalized induced module, with its actual inducing
line, exists on every valid set of induction coordinates. -/
theorem exists_principal_series (hd : d.IsValid) :
    ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z := by
  obtain ⟨W,hW⟩ := SectionSix.exists_unitary_full_inducing_coefficient
    Q Q.borelPairPresentation.separates hd
  have hj : Function.Injective (LieSubalgebra.inclusion Q.borel_le) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Q.levi ↦ z.val) h)
  obtain ⟨M,Z,f,hM,hf⟩ := two_right_adjoints Q.leviPair Q.splitLeviPair
    Q.cartanRestriction.toCoalgHom.toLinearMap (LieSubalgebra.inclusion Q.borel_le) hj W
  exact ⟨Z,W,M,f,hW,hM,hf⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
