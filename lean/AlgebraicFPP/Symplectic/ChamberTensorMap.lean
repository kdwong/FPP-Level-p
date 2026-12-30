import AlgebraicFPP.Symplectic.ChamberTensorTangent
import AlgebraicFPP.Symplectic.ChamberFrobeniusRestriction
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction

/-! The differential on each common two-dimensional plane of the Frobenius map. -/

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

abbrev chamberTensorFrobeniusMap (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V →
      ((Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) →ₗ[ℂ]
        (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  fun f ↦ quaternionicResidualOrdinaryUntwistedTensorMap s m
    detectingPositive detectingNegative τ hprod lam
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose

theorem hChamberTensorOriginalEvaluation (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w =
        quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
          (f (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w)) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f w
  change quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
      ((hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose (untwistedTensorVector detectingPositive detectingNegative τ hprod w)) =
    quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a
      (f ((pointRepresentation τ.action) (chamberCompactReordering m a) (untwistedTensorVector detectingPositive detectingNegative τ hprod w)))
  exact (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose_spec.1 (untwistedTensorVector detectingPositive detectingNegative τ hprod w)

theorem hChamberTensorLine (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (i : Fin s) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
          (TensorProduct.map
              (quaternionicCompactMatrixAction (s + m) detectingPositive.action
                (minusculeLineLieHom (i.castAdd m) X)) LinearMap.id w +
            TensorProduct.map LinearMap.id
              (quaternionicCompactMatrixAction s detectingNegative.action (minusculeLineLieHom i X)) w) =
        quaternionicSymmetricTensorFactorLieAction lam i X (chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f w) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f i X w
  exact quaternionicUntwistedTensorMap_line_differential s m
    detectingPositive detectingNegative τ hprod lam
    (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose i X w

end ClassicalFPP.SectionFive.Chamber
