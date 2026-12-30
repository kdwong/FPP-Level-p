import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorPrimitive
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientFunctional

/-! Projection of the inducing tensor onto its first quaternionic line. -/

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


variable {n : ℕ} (lam : Weight (n + 1))
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

private local instance projectionTensorGroup (d : Weight (n + 1)) :
    AddCommGroup (⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(d j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ


abbrev endCoefficientProjection (a : QuaternionicOrdinaryChamber (n + 1)) :
    (⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(lam j) (ℂ × ℂ)) →ₗ[ℂ]
      Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ) :=
  (TensorProduct.rid ℂ (Sym[ℂ]^(quaternionicChamberDegrees a lam 0) (ℂ × ℂ))).toLinearMap.comp
    ((TensorProduct.map LinearMap.id
      (quaternionicResidualFirstCoefficient
        (fun j : Fin n ↦ quaternionicChamberDegrees a lam j.succ))).comp
      ((piTensorHeadTail
        (fun j : Fin (n + 1) ↦ Sym[ℂ]^(quaternionicChamberDegrees a lam j) (ℂ × ℂ))).toLinearMap.comp
          (PiTensorProduct.reindex ℂ
            (fun j : Fin (n + 1) ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) a.1).toLinearMap))

theorem hEndCoefficientProjectionTensor (a : QuaternionicOrdinaryChamber (n + 1))
    (v : ∀ j : Fin (n + 1), Sym[ℂ]^(lam j) (ℂ × ℂ)) :
    (endCoefficientProjection lam) a (PiTensorProduct.tprod ℂ v) =
      (∏ j : Fin n, quaternionicLineFirstCoefficient
        (lam (a.1.symm j.succ)) (v (a.1.symm j.succ))) • v (a.1.symm 0) := by
  dsimp only [endCoefficientProjection, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [PiTensorProduct.reindex_tprod, piTensorHeadTail_tprod, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.rid_tmul]
  simp only [quaternionicResidualFirstCoefficient, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

theorem hEndCoefficientProjectionHighest (a : QuaternionicOrdinaryChamber (n + 1)) :
    (endCoefficientProjection lam) a (quaternionicResidualCoefficientHighest lam) =
      quaternionicLineComplexHighest (quaternionicChamberDegrees a lam 0) := by
  rw [quaternionicResidualCoefficientHighest, hEndCoefficientProjectionTensor]
  simp only [quaternionicLineFirstCoefficient_highest, Finset.prod_const_one, one_smul]

theorem hEndCoefficientProjectionFactor (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (z : ⨂[ℂ] j : Fin (n + 1), Sym[ℂ]^(lam j) (ℂ × ℂ)) :
    (endCoefficientProjection lam) a
        (quaternionicSymmetricTensorFactorLieAction lam (a.1.symm 0) X z) =
      quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
        ((endCoefficientProjection lam) a z) := by
  have he : ((endCoefficientProjection lam) a).comp
      (quaternionicSymmetricTensorFactorLieAction lam (a.1.symm 0) X) =
      (quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X).comp
        ((endCoefficientProjection lam) a) := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
      (s := fun j : Fin (n + 1) ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
    intro v
    let u := quaternionicCompactLineSymmetricLieAction (lam (a.1.symm 0)) X (v (a.1.symm 0))
    have htail : (∏ j : Fin n, quaternionicLineFirstCoefficient (lam (a.1.symm j.succ))
        (Function.update v (a.1.symm 0) u (a.1.symm j.succ))) =
        ∏ j : Fin n, quaternionicLineFirstCoefficient (lam (a.1.symm j.succ))
          (v (a.1.symm j.succ)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Function.update_of_ne (a.1.symm.injective.ne (Fin.succ_ne_zero j))]
    simp only [LinearMap.comp_apply]
    rw [quaternionicSymmetricTensorFactorLieAction_tprod]
    change (endCoefficientProjection lam) a (PiTensorProduct.tprod ℂ
      (Function.update v (a.1.symm 0) u)) =
      quaternionicCompactLineSymmetricLieAction (quaternionicChamberDegrees a lam 0) X
        ((endCoefficientProjection lam) a (PiTensorProduct.tprod ℂ v))
    rw [hEndCoefficientProjectionTensor, htail, Function.update_self,
      hEndCoefficientProjectionTensor, map_smul]
  exact LinearMap.congr_fun he z

end ClassicalFPP.SectionFive.Chamber
