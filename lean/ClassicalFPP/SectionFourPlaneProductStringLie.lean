import ClassicalFPP.SectionFourPlaneProductStringEquiv
import ClassicalFPP.SectionFourPlaneProductSmoothness
import ClassicalFPP.SectionFourPlaneProjectiveStringLie

/-! The differential on an elementary tensor of the actual real plane
coefficients. -/

noncomputable section

open Function Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator PiTensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "I₂" => 𝓘(ℝ, M)
local notation "𝔤₂" => GroupLieAlgebra I₂ G
local notation "V" => planeBasedEvenFunctions

private local instance : CompleteSpace M := FiniteDimensional.complete ℝ M
private local instance : ChartedSpace M G := Units.instChartedSpace

/-- For a smooth curve through the identity, the derivative of the
degree-two projective orbit is the prescribed Lie action of its tangent. -/
theorem hasDerivAt_planeProjectiveString_of_curve
    (γ : ℝ → G) (hγ : ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ γ) (h₀ : γ 0 = 1)
    (v : planeDiscreteCarrier) :
    HasDerivAt (fun t ↦ planeProjectiveFunctionRepresentation (γ t) (planeProjectiveStringMap v))
      (planeProjectiveStringMap (realLieAction (planeDiscreteActualLieAction 2)
        (mfderiv 𝓘(ℝ, ℝ) I₂ γ 0 1) v)) 0 := by
  let f (g : G) := planeProjectiveFunctionRepresentation g (planeProjectiveStringEquiv v).val
  have hf : ContMDiff I₂ 𝓘(ℝ, V) ∞ f :=
    contMDiff_planeProjective_orbit_of_compactFinite
      (planeProjectiveStringEquiv v).val (planeProjectiveStringEquiv v).property
  have hc := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := 𝓘(ℝ, V))
    (f := γ) (g := f) 0 (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    h₀ (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hc
  change deriv (f ∘ γ) 0 = _ at hc
  have hd := (((hf.comp hγ).mdifferentiableAt (by simp)).differentiableAt.hasDerivAt).congr_deriv hc
  exact hd.congr_deriv (planeProjectiveStringEquiv_realLie _ v)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For a smooth curve of plane blocks through the identity, the
derivative on an elementary tensor is the sum of the prescribed plane
Lie actions in their respective factors. -/
theorem hasDerivAt_planeProductString_tprod
    (γ : ℝ → I → G) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ (fun t ↦ γ t i))
    (h₀ : γ 0 = 1) (v : I → planeDiscreteCarrier) :
    HasDerivAt
      (fun t ↦ planeProductAction (γ t) (planeProductStringEquiv (PiTensorProduct.tprod ℂ v)).val)
      (∑ i, (planeProductStringEquiv (PiTensorProduct.tprod ℂ (update v i
        (realLieAction (planeDiscreteActualLieAction 2)
          (mfderiv 𝓘(ℝ, ℝ) I₂ (fun t ↦ γ t i) 0 1) (v i))))).val) 0 := by
  let f (t : ℝ) (i : I) := planeProjectiveFunctionRepresentation (γ t i) (planeProjectiveStringMap (v i))
  let D (i : I) := realLieAction (planeDiscreteActualLieAction 2)
    (mfderiv 𝓘(ℝ, ℝ) I₂ (fun t ↦ γ t i) 0 1) (v i)
  have hz (i : I) : γ 0 i = 1 := congrFun h₀ i
  have h := hasDerivAt_planeProductTensor f (fun i ↦ planeProjectiveStringMap (D i)) 0
    (fun i ↦ hasDerivAt_planeProjectiveString_of_curve _ (hγ i) (hz i) (v i))
  rw [planeProductStringEquiv_tprod]
  have hs : (fun t ↦ planeProductAction (γ t) (planeProductTensor (fun i ↦ planeProjectiveStringMap (v i)))) =
      (fun t ↦ planeProductTensor (f t)) := funext fun t ↦ planeProductAction_tensor (γ t) _
  rw [hs]
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  rw [planeProductStringEquiv_tprod]
  congr 1
  funext j
  by_cases hij : j = i
  · subst j
    simp only [update_self, D]
  · simp only [update_of_ne hij, f, hz, map_one, Module.End.one_apply]

end ClassicalFPP.SectionFour.RealPlane
