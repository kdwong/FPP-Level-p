import AlgebraicFPP.Symplectic.ChamberTensorResidual
import AlgebraicFPP.Symplectic.ChamberExchangeProjection

/-! The complementary Cartan under the chamber Frobenius map. -/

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


theorem hExchangeFrobeniusCartan (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (e : Fin 2 ↪ Fin s) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
        ((detectingTensorAction detectingPositive detectingNegative) (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
          exchangePlaneComplementTotal e) w) =
        exchangeFibreCartan lam e (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f e w
  let X := TauCeti.slFinTwoBasis ℂ 2
  have hline (j : ExchangePlaneComplement e) :
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
        ((detectingTensorAction detectingPositive detectingNegative) ((minusculeDiagonal (Pi.single (j.val.castAdd m) (1 : ℂ))).val,
          (minusculeDiagonal (Pi.single j.val (1 : ℂ))).val) w) =
          quaternionicSymmetricTensorFactorLieAction lam j.val X (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w) := by
    have h := hChamberTensorLine F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f j.val X w
    dsimp only [X] at h
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis] at h
    exact h
  have hresidual (j : Fin m) :
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
        ((detectingTensorAction detectingPositive detectingNegative) ((minusculeDiagonal (Pi.single (j.natAdd s) (1 : ℂ))).val, 0) w) = 0 := by
    rw [hTensorPositiveAction]
    have h := hChamberTensorResidualLine F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f j X w
    dsimp only [X] at h
    rw [minusculeLineLieHom_basis] at h
    exact h
  rw [hExchangeComplementCartanSum]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
    exchangeFibreCartan, hline, hresidual, Finset.sum_const_zero, add_zero]
  rfl

end ClassicalFPP.SectionFive.Chamber
