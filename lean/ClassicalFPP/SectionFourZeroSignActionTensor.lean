import ClassicalFPP.SectionFourZeroSignMovingAction
import ClassicalFPP.SectionFourZeroSignDetectionTensor

/-! The evaluated action as a linear functional on the noncompact tensor. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Module
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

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

/-- Evaluation at the identity after the Lie algebra action on the
specified compact copy in normalized induction. -/
def zeroSignEvaluatedLowerAction {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k)
    (ν : Module.Dual ℂ V₀)
    (f : letI := c; letI := ((N).principal (centralSubsetSignModule S.val) ν).coaction
      Hom ℂ A U ((N).principal (centralSubsetSignModule S.val) ν).V) :
    Module.Dual ℂ (M₀ ⊗[ℂ] U) :=
  let Z := centralSubsetSignModule S.val
  let X := (N).principal Z ν
  let _ := c
  let _ := X.coaction
  let e := (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν) Z
  let j := ((originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap).comp symplecticLower
  e.comp ((TensorProduct.lift X.action.toLinearMap).comp (TensorProduct.map j f.toLinearMap))

theorem zeroSignEvaluatedLowerAction_tmul
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k) (ν : Module.Dual ℂ V₀)
    (f : letI := c; letI := ((N).principal (centralSubsetSignModule S.val) ν).coaction
      Hom ℂ A U ((N).principal (centralSubsetSignModule S.val) ν).V)
    (B : M₀) (u : U) :
    let Z := centralSubsetSignModule S.val
    let X := (N).principal Z ν
    let e := (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν) Z
    zeroSignEvaluatedLowerAction c S ν f (B ⊗ₜ[ℂ] u) =
      e (X.action ((originalNativeSymplecticMatrixCoordinates n).lie.symm (symplecticLower B)) (f u)) := by
  rfl

/-- The difference of the two evaluated actions factors through the
trace functional and the one inducing coordinate of the lowest type. -/
theorem zeroSignEvaluatedLowerAction_sub
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (S : Set.powersetCard (Fin n) k) (J : Finset (Fin n))
    (ν : Module.Dual ℂ V₀) (v : ℂ)
    (f : ∀ w : Module.Dual ℂ V₀, letI := c
      letI := ((N).principal (centralSubsetSignModule S.val) w).coaction
      Hom ℂ A U ((N).principal (centralSubsetSignModule S.val) w).V)
    (I : U →ₗ[ℂ] E[k])
    (he : ∀ w (u : U),
      (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character w)
        (centralSubsetSignModule S.val) (f w u) = ((B₀).exteriorPower k).coord S (I u)) :
    let ν' := ν + v • zeroMovingLineDirection J
    let φ := TensorProduct.dualDistrib ℂ M₀ E[k]
      (symmetricTraceDualEquiv (signMovingDiagonal id J) ⊗ₜ[ℂ] ((B₀).exteriorPower k).coord S)
    zeroSignEvaluatedLowerAction c S ν' (f ν') - zeroSignEvaluatedLowerAction c S ν (f ν) =
      (v * -Complex.I) • φ.comp (TensorProduct.map LinearMap.id I) := by
  intro ν' φ
  apply TensorProduct.ext'
  intro B u
  rw [LinearMap.sub_apply, zeroSignEvaluatedLowerAction_tmul, zeroSignEvaluatedLowerAction_tmul]
  let X := (originalNativeSymplecticMatrixCoordinates n).lie.symm (symplecticLower B)
  have ha := zeroPrincipal_moving_evaluated_action_sub (centralSubsetSignModule S.val)
    c ν J v (f ν) (f ν') (fun u ↦ (he ν u).trans (he ν' u).symm) X u
  change _ =
    (v * zeroMovingLineEvaluation J X) • ((N).induction.parameterEvaluation (P).preservesBracket
      ((N).split.character ν) (centralSubsetSignModule S.val) (f ν u)) at ha
  rw [he ν u, zeroMovingLineEvaluation_traceDual] at ha
  change _ = (v * -Complex.I) • φ ((TensorProduct.map LinearMap.id I) (B ⊗ₜ[ℂ] u))
  rw [ha]
  simp only [φ, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.dualDistrib_apply,
    smul_eq_mul]
  let z := symmetricTraceDualEquiv (signMovingDiagonal id J) B
  let w := ((B₀).exteriorPower k).coord S (I u)
  change (v * (-Complex.I * z)) * w = (v * -Complex.I) * (z * w)
  ring

end ClassicalFPP.SectionFour
