import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedLieModule
import AlgebraicFPP.TangentRestrictionFormula
import ClassicalFPP.SectionSixCompactUnitaryPair
import ClassicalFPP.PairCoordinateTransport
import AlgebraicFPP.UnitaryDefiningColumns

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q

open ABPTV.ScalarCircle Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] {P : GKCoordinates A g} (R : P.Presentation)
  (s : (ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q) →ₐc[ℂ] A)

/-- The defining representation of a compact subgroup in the two blocks. -/
def restrictedColumns : Representation ℂ R.K (Fin (p+q) → ℂ) :=
  R.action (corestrictRationalComodule s.toCoalgHom (compactUnitaryDefiningRepresentation p q))

theorem restrictedColumns_array (k : R.K) :
    arrayOf (restrictedColumns p q R s k) = (U).map ((R.point k).comp s.toAlgHom) := by
  rw [← compactUnitaryDefiningRepresentation_point]
  apply congrArg (LinearMap.toMatrixAlgEquiv' :
    Module.End ℂ (V) ≃ₐ[ℂ] UnitaryMatrixLie p q)
  refine LinearMap.ext fun v ↦ (R.action_apply _ k v).trans ?_
  exact pairCoordinate_corestrict_atPoint s _ _ _

theorem restrictedColumns_closed (hs : Function.Surjective s) :
    ClosedColumns R.pair.group (restrictedColumns p q R s) := by
  let r := compactUnitaryFactorRestriction p q
  refine ⟨R.coord.toBialgHom.comp (s.comp r),
    R.coord.surjective.comp (hs.comp (compactLeviGeneralLinearRestriction_surjective _ _)),?_⟩
  intro k i j
  change R.point k (s (r (genericMatrix ℂ (p+q) i j))) =
    arrayOf (restrictedColumns p q R s k) i j
  rw [restrictedColumns_array]
  exact congrArg ((R.point k).comp s.toAlgHom) (congrArg
    (fun M : Matrix (Fin (p+q)) (Fin (p+q)) (B) ↦ M i j)
    (compactUnitaryFactorRestriction_matrix p q))

theorem restrictedColumns_action (hc : ∀ x : A, x*x=x → x=0 ∨ x=1)
    (f : g →ₗ⁅ℂ⁆ Matrix (Fin (p+q)) (Fin (p+q)) ℂ)
    (he : ∀ D, f (P.inclusion D) = (P₀).inclusion (coordinateTangentMap s D)) :
    IsGKModule R.pair (restrictedColumns p q R s) (columns f) := by
  letI := R
  let d := compactUnitaryDefiningRepresentation p q
  let c : TauCeti.Comodule ℂ A (V) := corestrictRationalComodule (D := A) («C» := B) s.toCoalgHom d
  unfold restrictedColumns
  refine compatible_of_connected P (R := R) hc _ (columns f) ?_
  intro D
  have hd := restricted_differential s d D
  change columns f (P.inclusion D) = (letI := c; lieAction (V) D)
  rw [hd]
  change Matrix.toLinAlgEquiv' (f (P.inclusion D)) = _
  rw [he]
  exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _

end ClassicalFPP.CompactFactor
