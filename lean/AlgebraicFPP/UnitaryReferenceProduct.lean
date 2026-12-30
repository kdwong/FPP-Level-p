import AlgebraicFPP.UnitaryRealProduct
import AlgebraicFPP.Symplectic.UnitaryReferenceContext

/-! Compact conjugation and the compact and tangent types in reference coordinates. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFive SectionSix ABPTV UnitaryPieri
variable {p q : ℕ} {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q) g} [R : P.Presentation]

local notation "K" => compactUnitaryFactorCoordinates p q

theorem product_conjugation {F : UnitarySignatureContext P p q}
    (C : UnitaryMatrixCoordinates F) (he : C.compact = (K)) :
    F.conjugation.coordinate =
      CoordinateConjugation.complexification (CompactUnitaryFactorAlgebra p q) := by
  let γ := CoordinateConjugation.complexification (CompactUnitaryFactorAlgebra p q)
  have hc : F.conjugation.coordinate.equiv = γ.equiv := by
    apply LinearEquiv.ext
    intro x
    have hx : γ.equiv (C.compact.coordinateChange (K) x) =
        C.compact.coordinateChange (K) (F.conjugation.coordinate.equiv x) :=
      C.real_product_change x
    have hid (y) : (K).coordinateChange (K) y = y :=
      (K).coordinate.symm_apply_apply y
    rw [he,hid,hid] at hx
    exact hx.symm
  change F.conjugation.coordinate = γ
  generalize F.conjugation.coordinate = a, γ = b at hc ⊢
  cases a
  cases b
  rw [CoordinateConjugation.mk.injEq]
  exact hc

theorem product_finite_type (m n : ℕ) :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra m n) :=
  Algebra.FiniteType.of_surjective (compactUnitaryFactorRestriction m n).toAlgHom
    (compactLeviGeneralLinearRestriction_surjective _ _)

variable {γ : PairConjugation P}
  (C : UnitaryMatrixCoordinates (UnitarySignatureContext.reference
    (compactUnitaryFactorCoordinates p q) γ))

theorem reference_compact (he : C.compact = (K)) : C.HasStandardCompactTypes := by
  apply C.hasCompactTypes_of_rows
  intro μ hμ
  rw [he]
  exact (K).ofHighestWeight_spec μ hμ

theorem reference_tangent (he : C.compact = (K)) : C.HasStandardTangentRepresentations := by
  refine ⟨plusCoordinates p q,minusCoordinates p q,?_,?_⟩
  · intro k x
    rw [he]
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using plusCoordinates_act (K) k x
  intro k x
  rw [he]
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using minusCoordinates_act (K) k x

end UnitaryMatrixCoordinates

end ClassicalFPP
