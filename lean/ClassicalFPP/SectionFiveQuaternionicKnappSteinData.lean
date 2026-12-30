import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import AlgebraicFPP.Symplectic.QuaternionicMemberTransport
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! The original quaternionic ordinary modules in signed inducing coordinates.

The chamber indices record a permutation of the inducing lines and a sign
on each resulting real exponent. A sign change preserves the compact
quaternionic line coefficient. The coefficient identifications use the
previously constructed coordinates on the actual finite inducing modules.
-/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryNormalizedData quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

/-- A chamber index consists of a permutation from the original line indices
to the new line indices, and a sign on each new line. Operators are indexed
by ordered pairs of these chamber indices. -/
abbrev QuaternionicOrdinaryChamber (s : ℕ) :=
  Equiv.Perm (Fin s) × (Fin s → ℤˣ)

/-- The original ordering and positive signs. -/
def quaternionicIdentityChamber (s : ℕ) : QuaternionicOrdinaryChamber s :=
  (Equiv.refl (Fin s), fun _ ↦ 1)

/-- The compact degrees in the new ordering. Quaternionic sign reflections
preserve the degree of the compact line coefficient. -/
def quaternionicChamberDegrees {s : ℕ}
    (a : QuaternionicOrdinaryChamber s) (lam : Fin s → ℕ) : Fin s → ℕ :=
  fun i ↦ lam (a.1.symm i)

/-- The signed real continuous exponents in the new ordering. -/
def quaternionicChamberExponents {s : ℕ}
    (a : QuaternionicOrdinaryChamber s) (x : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ ((a.2 i : ℤ) : ℝ) * x (a.1.symm i)

/-- The chamber grading in the original line coordinates. -/
def quaternionicChamberGrading {s : ℕ}
    (a : QuaternionicOrdinaryChamber s) : Fin s → ℝ :=
  fun j ↦ ((a.2 (a.1 j) : ℤ) : ℝ) * ((a.1 j).val + 1 : ℝ)

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m
  (quaternionicResidualRegularParameters s)
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification

/-- The actual normalized ordinary module with the indicated reordered
compact coefficients and signed continuous parameters. -/
def quaternionicChamberStandardModule
    (lam : Fin s → ℕ) (x : Fin s → ℝ) (a : QuaternionicOrdinaryChamber s) :
    Representations.{0} (P).pairCoordinates :=
  quaternionicResidualOrdinaryStandardModule s m
    (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a x)

/-- The common finite tensor coordinates on the actual inducing fibre.
The first map is the established coordinate equivalence for the original
finite coefficient; the second is Mathlib's tensor reindexing equivalence. -/
def quaternionicChamberFibreCoordinates
    (lam : Fin s → ℕ) (a : QuaternionicOrdinaryChamber s) :
    (Z (quaternionicChamberDegrees a lam)).V ≃ₗ[ℂ]
      (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  (quaternionicResidualOrdinaryFullCoefficientCoordinates s m
    (quaternionicChamberDegrees a lam)).trans
      (PiTensorProduct.reindex ℂ (fun i : Fin s ↦ Sym[ℂ]^(lam i) (ℂ × ℂ)) a.1).symm

/-- Original inducing evaluation in the common finite tensor coordinates.
Both the half-density and the compensating degree shifts remain those of
the original normalized ordinary standard module. -/
abbrev quaternionicChamberEvaluation
    (lam : Fin s → ℕ) (x : Fin s → ℝ) (a : QuaternionicOrdinaryChamber s) :=
  letI : AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  quaternionicOrdinaryMemberEvaluation s m d
    (V := (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (quaternionicResidualOrdinaryStandardParameters s m
      (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a x))
    (Z (quaternionicChamberDegrees a lam))
    (quaternionicChamberFibreCoordinates s m lam a)

/-- The actual ordinary modules for a parameter family in all chambers.
The empty inducing set and every residual rank are included. -/
def quaternionicChamberStandardFamily {Λ : Type*}
    (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ) :
    Λ → QuaternionicOrdinaryChamber s → Representations.{0} (P).pairCoordinates :=
  fun v a ↦ quaternionicChamberStandardModule s m lam (x v) a

end ClassicalFPP.SectionFive
