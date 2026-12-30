import AlgebraicFPP.Coordinates
import ClassicalFPP.ExternalUnitarySignatures

/-! The algebraic Harish-Chandra objects of a unitary chain. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.ABPTV
universe u
variable {B l : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} (R : P.Presentation)

/-- An object of the full subcategory with its given Harish-Chandra property. -/
abbrev ofCoordinates (M : Representations.{u} (R := R) P) (h : M.IsHarishChandra) : HC.{u} R.pair :=
  ⟨M,M.isHC_iff.mpr h⟩

theorem inCoordinates_ofCoordinates (M : Representations.{u} (R := R) P) (h : M.IsHarishChandra) :
    inCoordinates R (ofCoordinates R M h) = M := rfl

theorem ofCoordinates_simple (M : Representations.{u} (R := R) P) (h : M.IsHarishChandra) :
    Simple (ofCoordinates R M h) ↔ M.IsIrreducible := by
  rw [inCoordinates_simple, inCoordinates_ofCoordinates]

variable {A : Type u} [CommRing A] [HopfAlgebra ℝ A]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [E : S.Presentation]

variable {p q : ℕ} (F : UnitarySignatureContext S p q)
  (d : UnitaryBlockDatum p q) (hd : d.IsValid)

/-- The unitary representation attached to a valid block datum. -/
abbrev unitaryObject (hd : d.IsValid) : HC.{u} E.pair :=
  ofCoordinates E (F.representation d) (F.harishChandra d hd)

theorem unitaryObject_simple : Simple (unitaryObject (E := E) F d hd) :=
  (ofCoordinates_simple E _ _).mpr (F.irreducible d hd)

theorem unitaryObject_coordinates :
    inCoordinates E (unitaryObject (E := E) F d hd) = F.representation d :=
  inCoordinates_ofCoordinates E _ _

end ClassicalFPP.ABPTV
