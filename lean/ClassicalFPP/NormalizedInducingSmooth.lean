import SharedGK.Modules.Basic
import ClassicalFPP.NormalizedParabolicInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.NormalizedParabolic

variable {EB HB EM HM B M A Y : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [Group B] [TopologicalSpace B] [ChartedSpace HB B] (IB : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [Group M] [TopologicalSpace M] [ChartedSpace HM M] (IM : ModelWithCorners ℝ EM HM)
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M Y)
  (ρ ν : A →ₗ[ℝ] ℂ)

/-- Smooth inducing orbits require smoothness, but not discreteness, of the compact factor. -/
theorem contMDiff_inducing
    (hm : ContMDiff IB IM ∞ m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hδ : ∀ v : Y, ContMDiff IM 𝓘(ℝ, Y) ∞ (fun g ↦ δ g v)) (v : Y) :
    ContMDiff IB 𝓘(ℝ, Y) ∞ (fun b ↦ inducing m logA δ ρ ν b v) := by
  let L : A →L[ℝ] ℂ := (ν + ρ).toContinuousLinearMap
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff
  have hscalar := hexp.comp (L.contMDiff.comp hlog)
  have hsmul : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Y)) 𝓘(ℝ, Y) ∞
      (fun p : ℂ × Y ↦ p.1 • p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := Y)).contMDiff
  simpa [inducing_apply, L, Function.comp_def] using
    hsmul.comp (hscalar.prodMk ((hδ v).comp hm))

/-- A finite-dimensional smooth inducing representation gives the actual jointly smooth normalized action. -/
theorem contMDiff_inducing_action [Module.Finite ℂ Y]
    (hm : ContMDiff IB IM ∞ m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hδ : IsSmoothFiniteRepresentation (I := IM) inferInstance δ) :
    ContMDiff (IB.prod 𝓘(ℝ, Y)) 𝓘(ℝ, Y) ∞
      (fun p : B × Y ↦ inducing m logA δ ρ ν p.1 p.2) := by
  apply contMDiff_finiteRepresentation_action
  apply contMDiff_inducing IB IM m logA δ ρ ν hm hlog
  intro v
  exact contMDiff_linearMap_finite_orbit inferInstance δ hδ (LinearMap.id) v

end ClassicalFPP.NormalizedParabolic
