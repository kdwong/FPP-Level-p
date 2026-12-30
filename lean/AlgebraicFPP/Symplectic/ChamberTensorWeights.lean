import AlgebraicFPP.Symplectic.ChamberTensorMap
import ClassicalFPP.SectionFiveQuaternionicUntwistedHighestLift

/-! Lifting the highest coefficient with all compact weights prescribed. -/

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

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra s))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)


theorem hFullTensorWeights (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V,
      f ≠ 0 →
      ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
        w ≠ 0 ∧ chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w = quaternionicResidualCoefficientHighest lam ∧
          (∀ i : Fin s, (detectingTensorAction detectingPositive detectingNegative)
            ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
              (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
          ∀ j : Fin m, (detectingTensorAction detectingPositive detectingNegative)
            ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0 := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f hf
  have hφ : (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose ≠ 0 :=
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose_spec.2 hf
  obtain ⟨w, hw, hFw, ho, hr⟩ := quaternionicUntwistedTensorMap_lift_full_weights s m
    detectingPositive detectingNegative τ hprod lam
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose hφ
  have ho' (i : Fin s) :
      (detectingTensorAction detectingPositive detectingNegative) ((minusculeDiagonal (Pi.single (i.castAdd m) 1)).val,
        (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w := by
    change TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
        (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
      TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s detectingNegative.action
        (minusculeDiagonal (Pi.single i 1)).val) w = _
    exact ho i
  have hr' (j : Fin m) :
      (detectingTensorAction detectingPositive detectingNegative) ((minusculeDiagonal (Pi.single (j.natAdd s) 1)).val, 0) w = 0 := by
    change TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
        (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w +
      TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s detectingNegative.action 0) w = 0
    simpa using hr j
  exact ⟨w, hw, hFw, ho', hr'⟩

end ClassicalFPP.SectionFive.Chamber
