import ClassicalFPP.SectionFourZeroMovingAction
import AlgebraicFPP.Symplectic.MovingLineTensor
import AlgebraicFPP.Symplectic.PrincipalTensorAction
import AlgebraicFPP.Symplectic.EvaluationOnCopy
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.TensorEvaluation
import ClassicalFPP.SectionFourZeroSignMovingAction
import ClassicalFPP.SectionFourZeroSignDetectionTensor

/-! The evaluated action as a linear functional on the noncompact tensor. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Module
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 120000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open private zeroMovingLine_on_parabolic from ClassicalFPP.SectionFourZeroMovingAction

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n k : ℕ}
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation "N" => originalZeroFinePrincipalData n
local notation "M₀" => symmetricMatrices (Fin n)
local notation "V₀" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "B₀" => Pi.basisFun ℂ (Fin n)


abbrev zeroSignEvaluatedLowerAction {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k)
    (ν : Module.Dual ℂ V₀) :=
  (P).principalTensorAction (M := zeroSignCartanPair n) (N).induction (N).split
    (centralSubsetSignModule S.val) c
    (((originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap).comp symplecticLower)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ν

abbrev zeroSignEvaluatedLowerAction_tmul
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k) (ν : Module.Dual ℂ V₀) :=
  (P).principalTensorAction_pure (M := zeroSignCartanPair n) (N).induction (N).split
    (centralSubsetSignModule S.val) c
    (((originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap).comp symplecticLower)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ν

/-- The evaluated difference factors through the trace and the coordinate
of the inducing sign line. -/
abbrev zeroSignEvaluatedLowerAction_sub
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k) (J : Finset (Fin n))
    (ν : Module.Dual ℂ V₀) (v : ℂ) :=
  (P).principalTensorAction_on_line (M := zeroSignCartanPair n) (N).induction (N).split
    (centralSubsetSignModule S.val) c
    (((originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap).comp symplecticLower)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ν (zeroMovingLineDirection J) v (-Complex.I)
    (zeroMovingLineEvaluation J) (symmetricTraceDualEquiv (signMovingDiagonal id J))
    (((B₀).exteriorPower k).coord S) (fun _ _ h ↦ h) zeroSplitParabolic_tangent_sum
    (zeroMovingLine_on_parabolic J) (zeroMovingLineEvaluation_compact_zero J)
    (fun B ↦ zeroMovingLineEvaluation_traceDual J B)

end ClassicalFPP.SectionFour
