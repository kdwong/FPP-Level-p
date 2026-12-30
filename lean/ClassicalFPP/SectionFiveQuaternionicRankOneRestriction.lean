import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveExchangeAmbientGeometry
import ClassicalFPP.SectionFiveQuaternionicFirstEndGeometry
import Mathlib.LinearAlgebra.Isomorphisms

/-! Original rank-one coefficient restrictions and their induced operators.
No external Knapp--Stein theorem is assumed in these constructions. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient

private def coefficientImageOperator {U V W Z : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (R : U →ₗ[ℂ] W) (T : V →ₗ[ℂ] Z) (A : U →ₗ[ℂ] V)
    (h : R.ker ≤ (T.comp A).ker) : R.range →ₗ[ℂ] T.range := by
  let Q := T.rangeRestrict.comp A
  have hQ : R.ker ≤ Q.ker := by
    intro z hz
    exact Subtype.ext (h hz)
  exact (R.ker.liftQ Q hQ).comp R.quotKerEquivRange.symm.toLinearMap

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance chamberFibreAddGroup (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- Exchange of two adjacent ordered lines. The permutation and the two
signs are transported together, preserving each original signed line. -/
def quaternionicExchangeChamber (e : Fin 2 ↪ Fin s) (a : QuaternionicOrdinaryChamber s) :
    QuaternionicOrdinaryChamber s :=
  (a.1.trans (Equiv.swap (e 0) (e 1)), fun j ↦ a.2 (Equiv.swap (e 0) (e 1) j))

/-- The simple end reflection changes the sign of the first ordered line. -/
def quaternionicFirstEndChamber (a : QuaternionicOrdinaryChamber s) :
    QuaternionicOrdinaryChamber s :=
  (a.1, fun j ↦ if j.val = 0 then -a.2 j else a.2 j)

/-- The prescribed original end inclusion in every positive line rank. -/
def quaternionicFirstEndInclusion (hs : 0 < s) :
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1))) →ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := by
  cases s with
  | zero => omega
  | succ n => exact quaternionicFirstEndLieHom n m

private def restrictedCoefficient {V W l : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    [LieRing l] [LieAlgebra ℂ l] (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V) (e : V →ₗ[ℂ] W) :
    V →ₗ[ℂ] (UniversalEnvelopingAlgebra ℂ l →ₗ[ℂ] W) :=
  ((LinearMap.llcomp ℂ V V W e).comp (UniversalEnvelopingAlgebra.lift ℂ ρ).toLinearMap).flip

set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.ordinaryMember

/-- Restrict the actual original coefficient to the indicated Lie algebra.
The local coefficient space is the image in the linear maps from its
enveloping algebra to the original finite inducing coefficient. -/
def quaternionicChamberCoefficientRestriction {Λ : Type*}
    (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ) (v : Λ) (a : QuaternionicOrdinaryChamber s)
    {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε)) :
    (quaternionicChamberStandardFamily s m lam x v a).V →ₗ[ℂ]
      (UniversalEnvelopingAlgebra ℂ l →ₗ[ℂ] ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
  restrictedCoefficient ((quaternionicChamberStandardFamily s m lam x v a).action.comp i)
    (quaternionicChamberEvaluation s m lam (x v) a)

attribute [local irreducible] quaternionicChamberCoefficientRestriction

/-- The operator induced on an actual coefficient image.
Both its domain and codomain are images of original ordinary modules. -/
def quaternionicChamberRestrictionOperator {Λ : Type*}
    (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ)
    (v : Λ) (a b : QuaternionicOrdinaryChamber s)
    (A : quaternionicChamberStandardFamily s m lam x v a ⟶
      quaternionicChamberStandardFamily s m lam x v b)
    {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (i : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε))
    (hlocal : (quaternionicChamberCoefficientRestriction s m lam x v a i).ker ≤
      ((quaternionicChamberCoefficientRestriction s m lam x v b i).comp
        (Representations.linearMap A)).ker) :
    (quaternionicChamberCoefficientRestriction s m lam x v a i).range →ₗ[ℂ]
      (quaternionicChamberCoefficientRestriction s m lam x v b i).range :=
  coefficientImageOperator
    (quaternionicChamberCoefficientRestriction s m lam x v a i)
    (quaternionicChamberCoefficientRestriction s m lam x v b i) (Representations.linearMap A) hlocal

end ClassicalFPP.SectionFive
