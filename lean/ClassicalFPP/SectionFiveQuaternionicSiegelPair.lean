import ClassicalFPP.SectionFiveQuaternionicSiegelComplexification
import ClassicalFPP.SectionSixCompactUnitaryPair
import AlgebraicFPP.Symplectic.LieCoordinates
import SharedGK.CharacterTwists.Determinant

/-! The actual unitary Siegel pair and its full determinant characters. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance : LinearOrder (Fin p ⊕ Fin q) := inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "l₀" => quaternionicSiegelRealLie ε hε
local notation "g" => ℂ ⊗[ℝ] l₀

/-- The complexified original real Siegel algebra, with the fixed compact-factor indexing. -/
abbrev quaternionicSiegelComplexLie := ℂ ⊗[ℝ] quaternionicSiegelRealLie
  (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square (Fin p) (Fin q))

local notation "B" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "P" => compactUnitaryMatrixPair p q

def quaternionicSiegelMatrixCoordinates : g ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  (quaternionicSiegelComplexification ε hε).trans
    (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv).toLieEquiv

local notation "E" => quaternionicSiegelMatrixCoordinates p q

abbrev originalQuaternionicSiegelPair : GKCoordinates B g :=
  inLieCoordinates (P) (E)

def quaternionicSiegelDefiningGKModule : Representations.{0} (originalQuaternionicSiegelPair p q) :=
  inLieCoordinateModule (P) (E) (compactUnitaryDefiningGKModule p q)

theorem quaternionicSiegelDefiningGKModule_coaction :
    (quaternionicSiegelDefiningGKModule p q).coaction =
      (compactUnitaryDefiningGKModule p q).coaction :=
  inLieCoordinateModule_coaction (P) (E) (compactUnitaryDefiningGKModule p q)

instance quaternionicSiegelDefiningGKModule_finite :
    FiniteDimensional ℂ (quaternionicSiegelDefiningGKModule p q).V :=
  inferInstanceAs (FiniteDimensional ℂ (Fin (p + q) → ℂ))

theorem quaternionicSiegelDefiningGKModule_action (X : g) :
    LinearMap.toMatrixAlgEquiv' ((quaternionicSiegelDefiningGKModule p q).action X) = (E) X :=
  compactUnitaryDefiningGKModule_action p q ((E) X)

theorem quaternionicSiegelDefiningGKModule_compact (k : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint k (quaternionicSiegelDefiningGKModule p q).coaction) =
      (compactUnitaryFactorUniversal p q).val.map k := by
  rw [quaternionicSiegelDefiningGKModule_coaction]
  exact compactUnitaryDefiningGKModule_compact p q k

def quaternionicSiegelDeterminantCharacter (n : ℕ) : PairCharacter (originalQuaternionicSiegelPair p q) :=
  pairDeterminantCharacter (quaternionicSiegelDefiningGKModule p q) n

theorem quaternionicSiegelDeterminantCharacter_differential (n : ℕ) (X : g) :
    (quaternionicSiegelDeterminantCharacter p q n).differential X = (n : ℂ) * ((E) X).trace := by
  change (pairDeterminantCharacter (compactUnitaryDefiningGKModule p q) n).differential ((E) X) = _
  exact compactUnitaryDeterminant_differential p q n ((E) X)

theorem quaternionicSiegelDeterminantCharacter_point (n : ℕ) (k : B →ₐ[ℂ] ℂ) :
    k ((quaternionicSiegelDeterminantCharacter p q n).value : B) =
      ((compactUnitaryFactorUniversal p q).val.map k).det ^ n := by
  change k (GKCoordinates.determinantCoefficient (quaternionicSiegelDefiningGKModule p q).coaction ^ n) = _
  rw [quaternionicSiegelDefiningGKModule_coaction]
  exact compactUnitaryDeterminant_point p q n k

end ClassicalFPP.SectionFive
