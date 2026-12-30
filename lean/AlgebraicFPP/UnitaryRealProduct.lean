import AlgebraicFPP.UnitaryCompactProduct
import AlgebraicFPP.CompactSubgroupRealization

/-! Reality of the given algebraic compact coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
open SectionFive SectionSix ABPTV
open scoped OriginalCompactLeviRealPoints

open CompactMultiplicity CompactFactor SectionTen CompactHecke

/-- The change from the original coordinates to the standard real
product respects conjugation on the entire coordinate algebra. -/
theorem real_product_change (x : ℂ ⊗[ℝ] A) :
    let φ := C.compact.coordinateChange (compactUnitaryFactorCoordinates p q)
    (CoordinateConjugation.complexification (CompactUnitaryFactorAlgebra p q)).equiv
      (φ x) = φ (F.conjugation.coordinate.equiv x) := by
  intro φ
  apply (compactProduct p q).separating
  intro k
  let f := ((compactProduct p q).point k).ofConv
  let u := toConv ((complexPoint _ f).comp φ.toBialgHom.toAlgHom)
  have hs := congrArg (fun z : WithConv
    ((ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q) →ₐ[ℂ] ℂ) ↦ z.ofConv (φ x))
    (complexificationConjugation_fixed_realPoint f)
  have ht := congrArg (fun z : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) ↦ z.ofConv x)
    (C.real_product_fixed f)
  apply (starRingEnd ℂ).injective
  exact hs.trans ht.symm

end UnitaryMatrixCoordinates

end ClassicalFPP
