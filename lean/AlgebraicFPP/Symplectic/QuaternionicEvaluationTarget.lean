import ClassicalFPP.SectionFiveQuaternionicKnappSteinData

/-! Common fibre coordinates after the zero-character twist and after permutation of the split axes. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient quaternionicLieCentralizerHopfIdeal
  OrdinaryInduction.NormalizedData.parameterFunctor

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance chamberFibreAddGroup (lam : Fin s → ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

private local instance (c : Fin s → ℝ) :
    CommRing (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) :
    Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := Algebra.toModule
private local instance (c : Fin s → ℝ) :
    HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m c) := inferInstance
private local instance (c : Fin s → ℝ) : (quaternionicResidualOrdinaryLeviPair s m c).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m c

abbrev quaternionicNormalizedChamberFibre (lam : Fin s → ℕ) (a : QuaternionicOrdinaryChamber s) :
    (quaternionicResidualOrdinaryNormalizedCoefficient s m (quaternionicChamberDegrees a lam) 0).V
      →ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  (quaternionicChamberFibreCoordinates s m lam a).toLinearMap

abbrev quaternionicFamilyEvaluation {Λ : Type*} (lam : Fin s → ℕ)
    (x : Λ → Fin s → ℝ) (v : Λ) (a : QuaternionicOrdinaryChamber s) :
    (quaternionicChamberStandardFamily s m lam x v a).V
      →ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
  quaternionicChamberEvaluation s m lam (x v) a

end ClassicalFPP.SectionFive
