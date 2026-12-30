import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndCompactSpan
import ClassicalFPP.SectionFiveQuaternionicChamberLemmas
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import ClassicalFPP.SectionFiveQuaternionicFirstEndCore

/-! The split action and the uniqueness of the coefficient at the end wall. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : ℕ}
local notation "sz" => (n + 1)
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (sz + m) sz
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight (n + 1)}

private local instance chamberLocalTensorGroup (degrees : Weight sz) :
    AddCommGroup (⨂[ℂ] j : Fin sz, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters sz
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates sz m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair sz m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation sz m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters (n + 1) m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily sz m lam F.exponentsAt

theorem hEndCoefficientCoinduction (a : QuaternionicOrdinaryChamber sz)
    (z : (chamberFamily t.val a).V)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)))) :
    quaternionicChamberFibreCoordinates sz m lam a
      ((quaternionicFirstEndToCoinduction n m (quaternionicChamberDegrees a lam)
        (quaternionicChamberExponents a (F.exponentsAt t.val)) z) u) =
      quaternionicChamberCoefficientRestriction sz m lam F.exponentsAt t.val a
        (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)) z u := rfl

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  quaternionicResidualOrdinaryStandardModule CartanPair.parameterMemberEval CartanPair.ordinaryMemberEvaluation

theorem hEndChamberSplitEvaluation (a : QuaternionicOrdinaryChamber sz)
    (z : (chamberFamily t.val a).V) :
    quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a
        ((chamberFamily t.val a).action (quaternionicFirstEndInclusion sz m (Nat.succ_pos n)
          (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]).val) z) =
      (2 * (quaternionicChamberExponents a (F.exponentsAt t.val) 0 : ℂ) +
        2 * (m : ℂ) + 3) •
        quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a z := by
  have h := quaternionicFirstEndEvaluation_parabolic n m (quaternionicChamberDegrees a lam)
    (quaternionicChamberExponents a (F.exponentsAt t.val))
    (quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]) z
  have hsplit := h.trans (quaternionicFirstEndNormalizedInducingAction_split n m
    (quaternionicChamberDegrees a lam) (quaternionicChamberExponents a (F.exponentsAt t.val)) _)
  let E := quaternionicChamberFibreCoordinates sz m lam a
  exact (congrArg E hsplit).trans (map_smul E _ _)

theorem hEndChamberSpectralEvaluation (a : QuaternionicOrdinaryChamber sz)
    (r : ℝ) (hr : 0 < r) (Y : ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hY : ⁅(endSplit m), ⁅(endSplit m), Y⁆⁆ = (r : ℂ) ^ 2 • Y) (v : (chamberFamily t.val a).V) :
    (r : ℂ) • quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a
      ((chamberFamily t.val a).action (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) Y) v) +
    quaternionicChamberEvaluation sz m lam (F.exponentsAt t.val) a
      ((chamberFamily t.val a).action (quaternionicFirstEndInclusion sz m (Nat.succ_pos n) ⁅(endSplit m), Y⁆) v) = 0 := by
  have h := quaternionicFirstEndEvaluation_spectral_relation n m (quaternionicChamberDegrees a lam)
    (quaternionicChamberExponents a (F.exponentsAt t.val)) r hr Y hY v
  have transport {V W : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
      (E : V ≃ₗ[ℂ] W) {u w : V} (he : (r : ℂ) • u + w = 0) :
      (r : ℂ) • E u + E w = 0 := by
    rw [← map_smul, ← map_add, he, map_zero]
  exact transport (quaternionicChamberFibreCoordinates sz m lam a) h

end ClassicalFPP.SectionFive.Chamber
