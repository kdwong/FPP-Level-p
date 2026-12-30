import AlgebraicFPP.Symplectic.DominantCompactType
import AlgebraicFPP.Symplectic.UnitaryTangents
import AlgebraicFPP.HCObject
import ClassicalFPP.UnitaryBlockCharacters

/-! Standard unitary compact coordinates attached to a family of Harish–Chandra modules. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra ClassicalFPP.UnitaryPieri
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {p q : ℕ}

/-- The classified modules indexed by unitary block data. Only the
indices satisfying the parameter conditions are used. -/
structure UnitaryHCSeries (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation] (p q : ℕ) where
  object : UnitaryBlockDatum p q → HC.{0} R.pair
  simple : ∀ d, d.IsValid → Simple (object d)

namespace UnitaryHCSeries

variable {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
    (X : UnitaryHCSeries P p q) (K : UnitaryCompactCoordinates A p q) (γ : PairConjugation P)

abbrev moduleAt (d : UnitaryBlockDatum p q) : Representations.{0} P :=
  ABPTV.inCoordinates R (X.object d)

/-- The compact types and the two tangent actions are fixed by the
matrix coordinates, independently of the given family. -/
def context : UnitarySignatureContext P p q where
  conjugation := γ
  compactType := K.ofHighestWeight
  representation := X.moduleAt
  harishChandra d _ := ABPTV.inCoordinates_hc R (X.object d)
  irreducible d hd := (ABPTV.inCoordinates_simple R (X.object d)).mp (X.simple d hd)
  tangent := tangents K

variable (C : UnitaryMatrixCoordinates (X.context K γ))

theorem compactTypes (he : C.compact = K) : C.HasStandardCompactTypes := by
  apply C.hasCompactTypes_of_rows
  intro μ hμ
  rw [he]
  exact K.ofHighestWeight_spec μ hμ

theorem tangentTypes (he : C.compact = K) : C.HasStandardTangentRepresentations := by
  refine ⟨plusCoordinates p q,minusCoordinates p q,?_,?_⟩
  · intro k x
    rw [he]
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using plusCoordinates_act K k x
  intro k x
  rw [he]
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using minusCoordinates_act K k x

theorem standard (he : C.compact = K) (h : C.RealizesBlockData) : C.IsStandard :=
  ⟨X.compactTypes K γ C he,X.tangentTypes K γ C he,h⟩

end UnitaryHCSeries
end ClassicalFPP
