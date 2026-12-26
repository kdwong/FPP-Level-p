import ClassicalFPP.SectionSixComplexSpinLift
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Complex.Module

/-! The original real coordinate Clifford algebra inside its
complexification, with the induced real structure. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Scalar extension identifies the original real diagonal quadratic
space with the complex coordinate quadratic space. -/
def coordinateComplexificationIsometry (w : I → ℝ) :
    QuadraticMap.IsometryEquiv
      (QuadraticForm.baseChange ℂ (QuadraticMap.weightedSumSquares ℝ w))
      (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))) where
  toLinearEquiv := TensorProduct.piScalarRight ℝ ℂ ℂ I
  map_app' x := by
    have h : (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))).comp
        (TensorProduct.piScalarRight ℝ ℂ ℂ I).toLinearMap =
          QuadraticForm.baseChange ℂ (QuadraticMap.weightedSumSquares ℝ w) := by
      apply _root_.baseChange_ext
      intro v
      simp [QuadraticMap.comp_apply, TensorProduct.piScalarRight_apply,
        QuadraticMap.weightedSumSquares_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Algebra.smul_def]
    exact congrArg (fun q ↦ q x) h

/-- The full complex Clifford algebra is the scalar extension of the
original real Clifford algebra. -/
def coordinateCliffordComplexification (w : I → ℝ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))) ≃ₐ[ℂ]
      ℂ ⊗[ℝ] CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w) :=
  (CliffordAlgebra.equivOfIsometry (coordinateComplexificationIsometry w)).symm.trans
    (CliffordAlgebra.equivBaseChange ℂ (QuadraticMap.weightedSumSquares ℝ w))

theorem coordinateCliffordComplexification_ι (w : I → ℝ) (v : I → ℝ) :
    coordinateCliffordComplexification w
      (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ)))
        (fun i ↦ (v i : ℂ))) =
      1 ⊗ₜ[ℝ] CliffordAlgebra.ι (QuadraticMap.weightedSumSquares ℝ w) v := by
  have hv : (TensorProduct.piScalarRight ℝ ℂ ℂ I).symm (fun i ↦ (v i : ℂ)) = 1 ⊗ₜ[ℝ] v := by
    apply (TensorProduct.piScalarRight ℝ ℂ ℂ I).injective
    simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]
  change CliffordAlgebra.toBaseChange ℂ _
    (CliffordAlgebra.map (coordinateComplexificationIsometry w).symm.toIsometry
      (CliffordAlgebra.ι _ (fun i ↦ (v i : ℂ)))) = _
  rw [CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.toBaseChange ℂ _
    (CliffordAlgebra.ι _ ((TensorProduct.piScalarRight ℝ ℂ ℂ I).symm (fun i ↦ (v i : ℂ)))) = _
  rw [hv, CliffordAlgebra.toBaseChange_ι]

theorem coordinateCliffordComplexification_real (w : I → ℝ)
    (x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w)) :
    coordinateCliffordComplexification w (complexifyCoordinateClifford w x) = 1 ⊗ₜ[ℝ] x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ _, AlgEquiv.commutes]
      change (r : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra _) = 1 ⊗ₜ[ℝ] algebraMap ℝ _ r
      rw [show (r : ℂ) = r • (1 : ℂ) by simp, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one]
  | ι v =>
      rw [complexifyCoordinateClifford_ι]
      exact coordinateCliffordComplexification_ι w v
  | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem complexifyCoordinateClifford_injective (w : I → ℝ) :
    Function.Injective (complexifyCoordinateClifford w) := by
  intro x y h
  have ht := congrArg (coordinateCliffordComplexification w) h
  rw [coordinateCliffordComplexification_real, coordinateCliffordComplexification_real] at ht
  have he := congrArg (fun t ↦ (TensorProduct.lid ℝ
    (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w)))
      (TensorProduct.map Complex.reLm (LinearMap.id :
        CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w) →ₗ[ℝ] _) t)) ht
  simpa using he

/-- Conjugation of the scalar factor in the Clifford complexification. -/
def coordinateCliffordRealStructure (w : I → ℝ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))) ≃ₐ[ℝ]
      CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))) :=
  ((coordinateCliffordComplexification w).restrictScalars ℝ).trans
    ((Algebra.TensorProduct.congr Complex.conjAe
      (AlgEquiv.refl (R := ℝ) (A₁ := CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w)))).trans
        ((coordinateCliffordComplexification w).symm.restrictScalars ℝ))

theorem coordinateCliffordRealStructure_real (w : I → ℝ)
    (x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ w)) :
    coordinateCliffordRealStructure w (complexifyCoordinateClifford w x) =
      complexifyCoordinateClifford w x := by
  apply (coordinateCliffordComplexification w).injective
  change (coordinateCliffordComplexification w)
    ((coordinateCliffordComplexification w).symm
      ((Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ)))
        (coordinateCliffordComplexification w (complexifyCoordinateClifford w x)))) = _
  rw [AlgEquiv.apply_symm_apply, coordinateCliffordComplexification_real]
  simp

theorem coordinateCliffordRealStructure_involutive (w : I → ℝ) :
    Function.Involutive (coordinateCliffordRealStructure w) := by
  intro x
  apply (coordinateCliffordComplexification w).injective
  change (coordinateCliffordComplexification w)
    ((coordinateCliffordComplexification w).symm
      ((Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ)))
        ((coordinateCliffordComplexification w)
          ((coordinateCliffordComplexification w).symm
            ((Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl (R := ℝ)))
              (coordinateCliffordComplexification w x)))))) = _
  simp only [AlgEquiv.apply_symm_apply]
  generalize coordinateCliffordComplexification w x = t
  induction t with
  | zero => simp
  | tmul z a => simp
  | add u v hu hv => simpa only [map_add] using congrArg₂ (· + ·) hu hv

end ClassicalFPP.SectionSix
