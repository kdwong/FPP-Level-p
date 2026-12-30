import AlgebraicFPP.Symplectic.UnitaryChangedContext
import AlgebraicFPP.Symplectic.CoordinatePull
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! Lowest compact types of an arbitrary module in either set of
unitary coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)
local notation "M₀" => D.matrixCover C
open CategoryTheory

def undo_change (Y : Representations.{0} Q) :
    (L₀).pull ((M₀).pull Y) ≅ Y :=
  ((C.identifies D).equivalence RQ.separates).counitIso.app Y

theorem shifted_lowest (X : Representations.{0} P) (w : UnitaryWeight p q) :
    (T₀).IsLowestOnModule ((L₀).shifted (χ₀) X) w ↔ F.IsLowestOnModule X w := by
  unfold UnitarySignatureContext.IsLowestOnModule
  simp only [UnitarySignatureContext.onCover,SectionSeven.PairCover.shifted_occurs]

theorem reverse_lowest (Y : Representations.{0} Q) (w : UnitaryWeight p q) :
    (T₀).IsLowestOnModule Y w ↔ F.IsLowestOnModule ((M₀).pull Y) w := by
  let e : (L₀).shifted (χ₀) ((M₀).pull Y) ≅ Y :=
    PairCharacter.trivialOn_iso _ ≪≫ C.undo_change D Y
  exact ((T₀).isLowestOnModule_pairIso_iff e w).symm.trans (C.shifted_lowest D _ w)

theorem reverse_simple {Y : Representations.{0} Q} (hi : Y.IsIrreducible) :
    ((M₀).pull Y).IsIrreducible :=
  (D.identifies C).irreducible RP.separates hi

theorem reverse_hc {Y : Representations.{0} Q} (hc : Y.IsHarishChandra) :
    ((M₀).pull Y).IsHarishChandra :=
  (D.identifies C).harishChandra RP.separates hc

theorem reverse_form {Y : Representations.{0} Q}
    (hf : ∃ H : Y.InvariantHermitianForm (T₀).conjugation, H.toForm.Nondegenerate) :
    ∃ K : ((M₀).pull Y).InvariantHermitianForm F.conjugation, K.toForm.Nondegenerate := by
  obtain ⟨H,hh⟩ := hf
  obtain ⟨K,hK⟩ := (M₀).pull_form Y H
  exact ⟨K,by rw [hK]; exact hh⟩

end ClassicalFPP.UnitaryMatrixCoordinates
