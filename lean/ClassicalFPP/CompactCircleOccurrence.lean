import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedFibreDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold

namespace ClassicalFPP.CompactSections

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {E H F J M L V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace J]
  (IM : ModelWithCorners ℝ E H) (IL : ModelWithCorners ℝ F J)
  [Group M] [TopologicalSpace M] [ChartedSpace H M]
  [Group L] [TopologicalSpace L] [ChartedSpace J L]
  [AddCommGroup V] [Module ℂ V]

/-- A scalar factor in the original circle action contributes its actual derivative. -/
theorem imaginary_differential_of_scalar_curve
    (hV : Module.Finite ℂ V) (τ : Representation ℂ M V) (ρ : Representation ℂ L V)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV τ)
    (hρ : IsSmoothFiniteRepresentation (I := IL) hV ρ)
    (γ : ℝ → M) (η : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) IL ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (c : ℝ → ℂ) (hc₀ : c 0 = 1) (b : ℂ) (hc : HasDerivAt c b 0)
    (he : ∀ s v, τ (γ s) v = c s • ρ (η s) v) (v : V) :
    imaginaryFiniteRepresentationDifferential hV τ hτ (rootCompactGenerator (I := IM) γ hγ₀) v =
      imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := IL) η hη₀) v +
        (Complex.I * b) • v := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hd := hc.smul (orbit_hasDerivAt_zero hV ρ hρ e η hη hη₀ v)
  have hρ₀ : ρ (η 0) v = v := by simp [hη₀]
  rw [hc₀, one_smul, hρ₀] at hd
  have hf : (fun s ↦ c s • e (ρ (η s) v)) = fun s ↦ e (τ (γ s) v) := by
    funext s
    rw [he, map_smul]
  change HasDerivAt (fun s ↦ c s • e (ρ (η s) v)) _ 0 at hd
  rw [hf] at hd
  have hD : finiteOrbitDerivative (I := IM) hV τ v (rootCompactGenerator (I := IM) γ hγ₀) =
      finiteOrbitDerivative (I := IL) hV ρ v (rootCompactGenerator (I := IL) η hη₀) + b • v := by
    apply e.injective
    rw [map_add, map_smul]
    exact (orbit_hasDerivAt_zero hV τ hτ e γ hγ hγ₀ v).unique hd
  change Complex.I • finiteOrbitDerivative (I := IM) hV τ v (rootCompactGenerator (I := IM) γ hγ₀) =
    Complex.I • finiteOrbitDerivative (I := IL) hV ρ v (rootCompactGenerator (I := IL) η hη₀) +
      (Complex.I * b) • v
  rw [hD, smul_add, smul_smul]

variable [LieGroup IM ∞ M]

/-- A nonzero occurrence supplies its own nonzero fibre map and the circle differential identity. -/
theorem exists_evaluation_circle_relation
    {K Y : Type*} [Group K] [AddCommGroup Y] [Module ℂ Y]
    (i : M →* K) (hV : Module.Finite ℂ V)
    (τ : Representation ℂ K V) (ρ : Representation ℂ L V) (σ : Representation ℂ M Y)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV (τ.comp i))
    (hρ : IsSmoothFiniteRepresentation (I := IL) hV ρ)
    (hσ : IsSmoothLocallyFinite (I := IM) σ)
    (T : IntertwiningMap τ (coind i σ)) (hT : T ≠ 0)
    (γ : ℝ → M) (η : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) IL ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (c : ℝ → ℂ) (hc₀ : c 0 = 1) (t : ℝ)
    (hc : HasDerivAt c (-Complex.I * (t : ℂ)) 0)
    (he : ∀ s v, τ (i (γ s)) v = c s • ρ (η s) v) :
    ∃ φ : V →ₗ[ℂ] Y, φ ≠ 0 ∧ (∀ v, φ v = (T v).val 1) ∧
      ∀ v, (Complex.I • smoothLocallyFiniteDifferential hσ (rootCompactGenerator (I := IM) γ hγ₀))
          (φ v) =
        φ (imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := IL) η hη₀) v) +
          (t : ℂ) • φ v := by
  let f := coinducedIntertwiningEquiv i τ σ T
  have hf : f.toLinearMap ≠ 0 := by
    intro h
    apply evaluation_ne_zero i τ σ T hT
    exact IntertwiningMap.ext h
  refine ⟨f.toLinearMap, hf, fun _ ↦ rfl, ?_⟩
  intro v
  calc
    _ = f (imaginaryFiniteRepresentationDifferential hV (τ.comp i) hτ
        (rootCompactGenerator (I := IM) γ hγ₀) v) :=
      evaluation_imaginary_differential i τ σ IM hV hτ hσ T _ v
    _ = _ := by
      rw [imaginary_differential_of_scalar_curve IM IL hV (τ.comp i) ρ hτ hρ γ η
        hγ hη hγ₀ hη₀ c hc₀ (-Complex.I * (t : ℂ)) hc he]
      simp only [map_add, map_smul]
      congr 1
      simp [← mul_assoc, Complex.I_mul_I]

end ClassicalFPP.CompactSections
