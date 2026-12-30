import ClassicalFPP.SectionFiveQuaternionicOrdinaryTensorFactorAction
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction

/-! Tensor permutations and the action on each original inducing line. -/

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

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {s m : ℕ} {lam : Weight s}

private local instance chamberTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "d" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m d
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

theorem hTensorFactorReindex (a : QuaternionicOrdinaryChamber s) (i : Fin s)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
      a.1).toLinearMap.comp (quaternionicSymmetricTensorFactorLieAction lam i X) =
      (quaternionicSymmetricTensorFactorLieAction (quaternionicChamberDegrees a lam)
        (a.1 i) X).comp
        (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
          a.1).toLinearMap := by
  apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
    (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
  intro v
  unfold quaternionicChamberDegrees
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    quaternionicSymmetricTensorFactorLieAction_tprod, PiTensorProduct.reindex_tprod]
  apply congrArg (PiTensorProduct.tprod ℂ)
  let updated (k : Fin s) := fun j ↦ Function.update v k
    (quaternionicCompactLineSymmetricLieAction (lam k) X (v k)) (a.1.symm j)
  refine (congrArg updated (a.1.symm_apply_apply i).symm).trans ?_
  exact Function.update_comp_eq_of_injective' v a.1.symm.injective (a.1 i)
      (quaternionicCompactLineSymmetricLieAction (lam (a.1.symm (a.1 i))) X
        (v (a.1.symm (a.1 i))))

theorem hTensorFactorReindexInverse (a : QuaternionicOrdinaryChamber s) (i : Fin s)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ)) :
    (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
        (quaternionicSymmetricTensorFactorLieAction (quaternionicChamberDegrees a lam)
          (a.1 i) X z) =
      quaternionicSymmetricTensorFactorLieAction lam i X
        ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))
          a.1).symm z) := by
  apply (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).injective
  have h := LinearMap.congr_fun (hTensorFactorReindex a i X)
    ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm z)
  unfold quaternionicChamberDegrees at h ⊢
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

theorem hTensorHighestReindex (a : QuaternionicOrdinaryChamber s) :
    PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1
        (quaternionicResidualCoefficientHighest lam) =
      quaternionicResidualCoefficientHighest (quaternionicChamberDegrees a lam) := by
  simp only [quaternionicResidualCoefficientHighest, PiTensorProduct.reindex_tprod,
    quaternionicChamberDegrees] <;> rfl

theorem hChamberFibreHighest (a : QuaternionicOrdinaryChamber s) :
    quaternionicChamberFibreCoordinates s m lam a
        ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
          (quaternionicChamberDegrees a lam)).symm
          (quaternionicResidualCoefficientHighest (quaternionicChamberDegrees a lam))) =
      quaternionicResidualCoefficientHighest lam := by
  change (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
      ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
        (quaternionicChamberDegrees a lam))
        ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
          (quaternionicChamberDegrees a lam)).symm _)) = _
  rw [LinearEquiv.apply_symm_apply, ← hTensorHighestReindex,
    LinearEquiv.symm_apply_apply]

theorem hChamberFibreLine (a : QuaternionicOrdinaryChamber s) (i : Fin s)
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (z : (quaternionicResidualOrdinarySymmetricCoefficient s m
      (quaternionicChamberDegrees a lam)).V) :
    quaternionicChamberFibreCoordinates s m lam a
        ((quaternionicResidualOrdinarySymmetricCoefficient s m
          (quaternionicChamberDegrees a lam)).action
          (quaternionicOrdinaryLineLift s m (a.1 i)
            (quaternionicCompactLineDefiningMatrix X)) z) =
      quaternionicSymmetricTensorFactorLieAction lam i X
        (quaternionicChamberFibreCoordinates s m lam a z) := by
  change (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
      ((quaternionicResidualOrdinaryFullCoefficientCoordinates s m
        (quaternionicChamberDegrees a lam)) (_)) = _
  exact (congrArg (PiTensorProduct.reindex ℂ
      (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
    (quaternionicOrdinaryCoefficientCoordinates_lineLift s m
      (quaternionicChamberDegrees a lam) (a.1 i) X z)).trans
      (hTensorFactorReindexInverse a i X _)

theorem hTensorProductReindex (a : QuaternionicOrdinaryChamber s)
    (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ)
    (z : ⨂[ℂ] j : Fin s, Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ)) :
    (PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm
        (PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q (a.1.symm j)).val)
          (quaternionicChamberDegrees a lam j)) z) =
      PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
        (symplecticLinePairAction (q j).val) (lam j))
        ((PiTensorProduct.reindex ℂ (fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).symm z) := by
  exact
    (PiTensorProduct.map_reindex_symm (R := ℂ)
      (fun j : Fin s ↦ symmetricPowerLinearMap (symplecticLinePairAction (q j).val) (lam j))
      a.1 z).symm

theorem hFullCoefficientProduct (degrees : Weight s)
    (q : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
    (z : (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).V) :
    quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees
        (atPoint (quaternionicOrdinaryCompactProductEval s m
          (quaternionicResidualRegularParameters s) q)
          (quaternionicResidualOrdinarySymmetricCoefficient s m degrees).coaction z) =
      PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
        (symplecticLinePairAction (q.1 j).val) (degrees j))
        (quaternionicResidualOrdinaryFullCoefficientCoordinates s m degrees z) := by
  let B := quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
  letI : CommRing B := inferInstance
  letI : Algebra ℂ B := inferInstance
  letI : Module ℂ B := Algebra.toModule
  letI : HopfAlgebra ℂ B := inferInstance
  have hcoords :=
    (pairTensorFoldEquivariantCoordinates
      (P := quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s))
      (fun j : Fin s ↦ quaternionicResidualOrdinarySymmetricLine s m j (degrees j))
      (fun j ↦ Sym[ℂ]^(degrees j) (ℂ × ℂ))
      (fun j ↦ quaternionicResidualOrdinarySymmetricLineCoordinates s m j (degrees j))).property.1
      (quaternionicOrdinaryCompactProductEval s m (quaternionicResidualRegularParameters s) q)
      (fun j ↦ symmetricPowerLinearMap (symplecticLinePairAction (q.1 j).val) (degrees j))
      (fun j u ↦ quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct
        s m q j (degrees j) u)
  exact LinearMap.congr_fun hcoords z

end ClassicalFPP.SectionFive.Chamber
