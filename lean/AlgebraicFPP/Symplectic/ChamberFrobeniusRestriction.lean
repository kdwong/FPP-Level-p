import AlgebraicFPP.Symplectic.ChamberFrobeniusMap
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductIntertwiners

/-! Rationality of the map into the symmetric inducing coefficient for every chamber. -/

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
variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)

include hChamberEvaluationInjective

theorem hOriginalChamberFrobeniusAll («η» : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a : QuaternionicOrdinaryChamber s) :
    letI := «η».action
    letI := (chamberFamily t.val a).coaction
    ∀ f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin «η».dim → ℂ) (chamberFamily t.val a).V,
      let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
      letI : CommRing B := inferInstance
      letI : Algebra ℂ B := inferInstance
      letI : Module ℂ B := Algebra.toModule
      letI : HopfAlgebra ℂ B := inferInstance
      let r := (quaternionicLieCentralizerRestriction (s + m) s
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
          (quaternionicResidualRegularParameters s))).hom
      letI : TauCeti.Comodule ℂ B (Fin «η».dim → ℂ) := corestrictRationalComodule r.toCoalgHom «η».action
      letI := (quaternionicResidualOrdinarySymmetricCoefficient s m lam).coaction
      ∃ φ : TauCeti.Comodule.Hom ℂ B (Fin «η».dim → ℂ)
          (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V,
        (∀ v, quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam (φ v) =
          compactChamberFrobeniusMap F t «η» a f v) ∧ (f ≠ 0 → φ ≠ 0) := by
  letI := «η».action
  letI := (chamberFamily t.val a).coaction
  intro f
  let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
  letI : CommRing B := inferInstance
  letI : Algebra ℂ B := inferInstance
  letI : Module ℂ B := Algebra.toModule
  letI : HopfAlgebra ℂ B := inferInstance
  let r := (quaternionicLieCentralizerRestriction (s + m) s
    ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m
      (quaternionicResidualRegularParameters s))).hom
  let c := corestrictRationalComodule (C := globalCoordinates) (D := B) r.toCoalgHom «η».action
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let F₀ := C.symm.toLinearMap.comp (compactChamberFrobeniusMap F t «η» a f)
  have hcolinear : (F₀.rTensor B).comp c.coact = Z.coaction.coact.comp F₀ := by
    apply (quaternionicResidualOrdinaryCompact_colinear_iff_product s m c Z.coaction F₀).mpr
    intro q v
    have hsource : atPoint (quaternionicOrdinaryCompactProductEval s m
          (quaternionicResidualRegularParameters s) q) c v =
        (pointRepresentation «η».action) (inducingCompactPoint s m q) v := by
      have he := SectionFour.pairCoordinate_corestrict_atPoint r «η».action
        (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q) v
      exact he.trans (congrArg (fun p ↦ atPoint p «η».action v) (hInducingCompactPoint q).symm)
    let L := compactChamberFrobeniusMap F t «η» a f
    let T := PiTensorProduct.map
      (fun j ↦ symmetricPowerLinearMap (symplecticLinePairAction (q.1 j).val) (lam j))
    have hCF (u : Fin «η».dim → ℂ) : C (F₀ u) = L u := C.apply_symm_apply _
    have he := (congrArg L hsource).trans (hCompactChamberFrobeniusProduct F t «η» a f q v)
    have ht := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct
      s m q lam (F₀ v)
    exact C.injective ((hCF _).trans (he.trans ((congrArg T (hCF v).symm).trans ht.symm)))
  letI := c
  letI := Z.coaction
  refine ⟨⟨F₀, hcolinear⟩, ?_, ?_⟩
  · intro v
    exact C.apply_symm_apply (compactChamberFrobeniusMap F t «η» a f v)
  · intro hf hzero
    apply hCompactChamberFrobeniusNonzero F t hChamberEvaluationInjective «η» a f hf
    apply LinearMap.ext
    intro v
    have he := congrArg (fun ψ : TauCeti.Comodule.Hom ℂ B (Fin «η».dim → ℂ) Z.V ↦ C (ψ v)) hzero
    exact (C.apply_symm_apply (compactChamberFrobeniusMap F t «η» a f v)).symm.trans
      (he.trans C.map_zero)

end ClassicalFPP.SectionFive.Chamber
