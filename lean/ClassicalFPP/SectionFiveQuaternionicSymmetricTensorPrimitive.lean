import ClassicalFPP.SectionFiveQuaternionicRationalLinePrimitive
import ClassicalFPP.RationalPiTensorFactor
import ClassicalFPP.FiniteSl2HighestEquivalence

/-! The independent sl2 action and primitive vector on the literal symmetric tensor coefficient. -/

noncomputable section
open LieAlgebra LieModule TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {s : ℕ} (lam : Fin s → ℕ)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "W" => ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)

local instance tensorAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ

/-- The original rational action of a single quaternionic line on the
literal external tensor coefficient. -/
@[instance_reducible] def quaternionicSymmetricTensorFactorComodule (i : Fin s) :
    TauCeti.Comodule ℂ B W :=
  piTensorFactorComodule (V := fun j ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) i
    (quaternionicCompactLineSymmetric (lam i))

/-- The prescribed sl2 action on one symmetric tensor factor. -/
def quaternionicSymmetricTensorFactorLieAction (i : Fin s) : a →ₗ⁅ℂ⁆ Module.End ℂ W :=
  letI := quaternionicSymmetricTensorFactorComodule lam i
  (lieAction W).comp quaternionicCompactLineTangentHom

theorem quaternionicSymmetricTensorFactorLieAction_tprod (i : Fin s) (X : a)
    (v : ∀ j, Sym[ℂ]^(lam j) (ℂ × ℂ)) :
    quaternionicSymmetricTensorFactorLieAction lam i X (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ
        (Function.update v i (quaternionicCompactLineSymmetricLieAction (lam i) X (v i))) := by
  simpa only [quaternionicSymmetricTensorFactorLieAction,
    quaternionicSymmetricTensorFactorComodule, LieHom.comp_apply,
    quaternionicCompactLineSymmetricLieAction, lieAction_apply] using
    piTensorFactorComodule_differential_tprod i (quaternionicCompactLineSymmetric (lam i))
      (quaternionicCompactLineTangentHom X) v

theorem quaternionicSymmetricTensorFactorLieAction_commute (i j : Fin s) (hij : i ≠ j)
    (X Y : a) :
    ⁅quaternionicSymmetricTensorFactorLieAction lam i X,
      quaternionicSymmetricTensorFactorLieAction lam j Y⁆ = 0 := by
  apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
    (s := fun i : Fin s ↦ Sym[ℂ]^(lam i) (ℂ × ℂ)))
  intro v
  change quaternionicSymmetricTensorFactorLieAction lam i X
      (quaternionicSymmetricTensorFactorLieAction lam j Y (PiTensorProduct.tprod ℂ v)) -
    quaternionicSymmetricTensorFactorLieAction lam j Y
      (quaternionicSymmetricTensorFactorLieAction lam i X (PiTensorProduct.tprod ℂ v)) = 0
  simp only [quaternionicSymmetricTensorFactorLieAction_tprod,
    Function.update_of_ne hij, Function.update_of_ne hij.symm]
  rw [Function.update_comm hij.symm]
  exact sub_self _

/-- All independent factors act through the existing finite direct-sum
Lie algebra structure. -/
def quaternionicSymmetricTensorLieAction : (⨁ _ : Fin s, a) →ₗ⁅ℂ⁆ Module.End ℂ W :=
  DirectSum.toLieAlgebra (Module.End ℂ W) (quaternionicSymmetricTensorFactorLieAction lam)
    (fun i j hij X Y ↦ quaternionicSymmetricTensorFactorLieAction_commute lam i j hij X Y)

theorem quaternionicSymmetricTensorLieAction_of (i : Fin s) (X : a) :
    quaternionicSymmetricTensorLieAction lam (DirectSum.of (fun _ : Fin s ↦ a) i X) =
      quaternionicSymmetricTensorFactorLieAction lam i X := by
  change DirectSum.toModule ℂ (Fin s) (Module.End ℂ W)
    (fun j ↦ (quaternionicSymmetricTensorFactorLieAction lam j).toLinearMap)
      (DirectSum.lof ℂ (Fin s) (fun _ : Fin s ↦ a) i X) = _
  simp only [DirectSum.toModule_lof]
  rfl

/-- The paper's literal external highest tensor is primitive of joint
weight lambda under the prescribed independent sl2 factors. -/
theorem quaternionicSymmetricTensor_primitive :
    quaternionicResidualCoefficientHighest lam ≠ 0 ∧
      (∀ i : Fin s, quaternionicSymmetricTensorLieAction lam (finiteSl2Generator i 2)
        (quaternionicResidualCoefficientHighest lam) =
          (lam i : ℂ) • quaternionicResidualCoefficientHighest lam) ∧
      (∀ i : Fin s, quaternionicSymmetricTensorLieAction lam (finiteSl2Generator i 0)
        (quaternionicResidualCoefficientHighest lam) = 0) := by
  refine ⟨quaternionicResidualCoefficientHighest_ne_zero lam, ?_, ?_⟩
  · intro i
    rw [finiteSl2Generator, quaternionicSymmetricTensorLieAction_of,
      quaternionicResidualCoefficientHighest, quaternionicSymmetricTensorFactorLieAction_tprod,
      (quaternionicCompactLineSymmetric_primitive (lam i)).2.1]
    simpa only [Function.update_eq_self] using
      (PiTensorProduct.tprod ℂ (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))).map_update_smul
        (fun j ↦ quaternionicLineComplexHighest (lam j)) i (lam i : ℂ)
        (quaternionicLineComplexHighest (lam i))
  · intro i
    rw [finiteSl2Generator, quaternionicSymmetricTensorLieAction_of,
      quaternionicResidualCoefficientHighest, quaternionicSymmetricTensorFactorLieAction_tprod,
      (quaternionicCompactLineSymmetric_primitive (lam i)).2.2]
    exact (PiTensorProduct.tprod ℂ (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ))).map_update_zero
      (fun j ↦ quaternionicLineComplexHighest (lam j)) i

end ClassicalFPP.SectionFive
