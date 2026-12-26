import ClassicalFPP.SectionFourPlaneProductAction
import ClassicalFPP.SectionFourPlaneProjectiveModeOrbits
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! Smooth orbits and the differential of the elementary product
coefficient. -/

noncomputable section

open Function
open scoped ContDiff Manifold Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "V" => planeProductFunctions I

private local instance : CompleteSpace M := FiniteDimensional.complete ℝ M
private local instance : ChartedSpace M G := Units.instChartedSpace

/-- Differentiation of an elementary product replaces one factor at a
time by its derivative. -/
theorem hasDerivAt_planeProductTensor (f : ℝ → I → ↥planeBasedEvenFunctions)
    (v : I → ↥planeBasedEvenFunctions) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t) :
    HasDerivAt (fun s ↦ planeProductTensor (f s))
      (∑ i, planeProductTensor (update (f t) i (v i))) t := by
  let A := (planeProductTensor (I := I)).restrictScalars ℝ
  have ha := (A.hasFDerivAt (f t)).comp_hasDerivAt t (hasDerivAt_pi.mpr h)
  simpa only [A, Function.comp_def, ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousMultilinearMap.coe_restrictScalars] using ha

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] {IP : ModelWithCorners ℝ E H}

/-- Simultaneous smooth changes in the actual plane matrices give smooth
orbits on the span of joint Laurent modes. -/
theorem contMDiff_planeProduct_orbit_of_mem_span (g : P → I → G)
    (hg : ∀ i, ContMDiff IP 𝓘(ℝ, M) ∞ (fun p ↦ g p i))
    (v : V) (hv : v ∈ planeProductModeSpan (I := I)) :
    ContMDiff IP 𝓘(ℝ, V) ∞ (fun p ↦ planeProductAction (g p) v) := by
  change v ∈ Submodule.span ℂ (Set.range (planeProductMode (I := I))) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m, rfl⟩ := hv
    let F (p : P) (i : I) := planeProjectiveFunctionRepresentation (g p i) (planeProjectiveMode (m i))
    have hF : ContMDiff IP 𝓘(ℝ, I → ↥planeBasedEvenFunctions) ∞ F :=
      contMDiff_pi_space.mpr (fun i ↦ (contMDiff_planeProjectiveMode_orbit (m i)).comp (hg i))
    have hT : ContMDiff 𝓘(ℝ, I → ↥planeBasedEvenFunctions) 𝓘(ℝ, V) ∞ (planeProductTensor (I := I)) :=
      ((planeProductTensor (I := I)).restrictScalars ℝ).contDiff.contMDiff
    exact (hT.comp hF).congr (fun p ↦ planeProductAction_tensor (g p) _)
  | zero =>
    exact (contMDiff_const : ContMDiff IP 𝓘(ℝ, V) ∞ (fun _ : P ↦ (0 : V))).congr
      (fun p ↦ map_zero (planeProductAction (g p)))
  | add v w _ _ hv hw =>
    exact (hv.add hw).congr (fun p ↦ map_add (planeProductAction (g p)) v w)
  | smul c v _ hv =>
    let S := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
    exact (S.contMDiff.comp hv).congr (fun p ↦ map_smul (planeProductAction (g p)) c v)

end ClassicalFPP.SectionFour.RealPlane

