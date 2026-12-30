import AlgebraicFPP.Symplectic.ChamberEndProjection
import AlgebraicFPP.Symplectic.ChamberEndCartan
import AlgebraicFPP.Symplectic.ChamberTensorWeights
import ClassicalFPP.SectionFiveExchangeComplementCartan

/-! Projections of the inducing tensor at the end wall and at an exchange wall. -/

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
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight (n + 1)}

private local instance chamberLocalTensorGroup (degrees : Weight (n + 1)) :
    AddCommGroup (⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters (n + 1)
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates (n + 1) m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair (n + 1) m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation (n + 1) m regPrm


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
local notation "chamberFamily" => quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra ((n + 1) + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber (n + 1)) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)) V),
        letI := c
        letI := (quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra ((n + 1) + m) (n + 1)) V (quaternionicChamberStandardFamily (n + 1) m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt u.val) a (g z)) → f = g)


abbrev endTensorFrobeniusMap (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V →
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ]
        Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ) :=
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  fun f ↦ (endCoefficientProjection lam a).comp (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f)

theorem hEndTensorFrobeniusLine (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      endTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
          (TensorProduct.map
              (quaternionicCompactMatrixAction ((n + 1) + m) detectingPositive.action
                (minusculeLineLieHom ((a.1.symm 0).castAdd m) X)) LinearMap.id w +
            TensorProduct.map LinearMap.id
              (quaternionicCompactMatrixAction (n + 1) detectingNegative.action
                (minusculeLineLieHom (a.1.symm 0) X)) w) =
        quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
          (endTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f X w
  exact (congrArg (endCoefficientProjection lam a)
    (hChamberTensorLine F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f (a.1.symm 0) X w)).trans
      (hEndCoefficientProjectionFactor lam a X (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w))

theorem hEndTensorHighest (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V),
      f ≠ 0 →
      ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
        w ≠ 0 ∧ endTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w =
            quaternionicLineComplexHighest (quaternionicChamberDegrees a lam 0) ∧
          (detectingTensorAction detectingPositive detectingNegative) (endComplementPair m a) w =
            ((∑ j ∈ Finset.univ.erase (a.1.symm (0 : Fin (n + 1))), lam j : ℕ) : ℂ) • w := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f hf
  obtain ⟨w, hw, hFw, ho, _⟩ := hFullTensorWeights F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f hf
  refine ⟨w, hw, ?_, ?_⟩
  · change endCoefficientProjection lam a (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w) = _
    rw [hFw, hEndCoefficientProjectionHighest]
  · simp only [endComplementPair, map_sum, LinearMap.sum_apply, ho,
      ← Finset.sum_smul, Nat.cast_sum]

theorem hEndTensorOriginalEvaluation (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      endTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w =
        endCoefficientProjection lam a
          (quaternionicChamberEvaluation (n + 1) m lam (F.exponentsAt t.val) a
            (f (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w))) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f w
  exact congrArg (endCoefficientProjection lam a) (hChamberTensorOriginalEvaluation F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w)

theorem hChamberTensorHighest (a : QuaternionicOrdinaryChamber (n + 1)) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V,
      f ≠ 0 →
      ∃ w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ),
        w ≠ 0 ∧ chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w = quaternionicResidualCoefficientHighest lam ∧
          ∀ e : Fin 2 ↪ Fin (n + 1),
            (detectingTensorAction detectingPositive detectingNegative) (exchangePlaneComplementTotal (e.trans (Fin.castAddEmb m)),
              exchangePlaneComplementTotal e) w =
                ((∑ j : ExchangePlaneComplement e, lam j.val : ℕ) : ℂ) • w := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f hf
  obtain ⟨w, hw, hFw, ho', hr'⟩ := hFullTensorWeights F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f hf
  refine ⟨w, hw, hFw, fun e ↦ ?_⟩
  simpa only [Nat.cast_sum] using
    exchangePlane_complement_weight_of_full_coordinate_weights (n + 1) m (detectingTensorAction detectingPositive detectingNegative) e
      (fun i ↦ (lam i : ℂ)) w ho' hr'

end ClassicalFPP.SectionFive.Chamber
