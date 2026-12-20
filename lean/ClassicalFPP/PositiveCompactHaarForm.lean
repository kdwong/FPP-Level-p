import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarHermitianForm
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Representation MeasureTheory Langlands.RealCoveringGroups
open scoped ContDiff Manifold

namespace ClassicalFPP.NormalizedParabolic

variable {C K EK HK V : Type*} [Group C] [Group K] [TopologicalSpace K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
  [AddCommGroup V] [Module ℂ V]
  (i : C →* K) (ρ : Representation ℂ C V)

local notation "T[" I "," j "," σ "]" =>
  Subrepresentation.toSubmodule (smoothLocallyFinitePart I (coind j σ))

/-- Positivity of the inducing form implies positivity of its Haar integral,
without a topology or a finite-dimensionality hypothesis on the inducing space. -/
theorem compactHaarForm_positive
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (H : T[IK,i,ρ] →ₗ⋆[ℂ] T[IK,i,ρ] →ₗ[ℂ] ℂ)
    (hH : ∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) :
    ∀ v ≠ 0, 0 < (H v v).re := by
  intro v hv
  obtain ⟨k, hk⟩ : ∃ k, v.val.val k ≠ 0 := by
    by_contra! hz
    apply hv
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact hz k
  have hc : Continuous (fun k ↦ b (v.val.val k) (v.val.val k)) :=
    (compactInducedValue_sesquilinear_exp_derivative (IK := IK) i ρ b 0 v v).1
  have hi : Integrable (fun k ↦ b (v.val.val k) (v.val.val k)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : (H v v).re = ∫ k, (b (v.val.val k) (v.val.val k)).re ∂μ := by
    rw [hH]
    exact (integral_re hi).symm
  rw [hr]
  have hn (x : K) : 0 ≤ (b (v.val.val x) (v.val.val x)).re := by
    by_cases hx : v.val.val x = 0
    · simp [hx]
    · exact le_of_lt (hb _ hx)
  exact integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp hc)
    ((Complex.continuous_re.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hn (ne_of_gt (hb _ hk))

theorem compactHaarForm_separatingLeft
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (H : T[IK,i,ρ] →ₗ⋆[ℂ] T[IK,i,ρ] →ₗ[ℂ] ℂ)
    (hH : ∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) :
    H.SeparatingLeft := by
  intro v hv
  by_contra hn
  exact (ne_of_gt (compactHaarForm_positive i ρ μ b hb H hH v hn))
    (congrArg Complex.re (hv v))

end ClassicalFPP.NormalizedParabolic
