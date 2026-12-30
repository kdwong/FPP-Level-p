import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold

namespace ClassicalFPP.CompactSections

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {M K V Y E H : Type*} [Group M] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  (i : M →* K) (τ : Representation ℂ K V) (σ : Representation ℂ M Y)

/-- A nonzero compact occurrence has nonzero evaluation at the identity. -/
theorem evaluation_ne_zero (T : IntertwiningMap τ (coind i σ)) (hT : T ≠ 0) :
    coinducedIntertwiningEquiv i τ σ T ≠ 0 := by
  intro h
  apply hT
  exact (coinducedIntertwiningEquiv i τ σ).injective (h.trans (map_zero _).symm)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (IM : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [LieGroup IM ∞ M]

/-- Evaluation differentiates on the original, possibly infinite-dimensional inducing fibre. -/
theorem evaluation_imaginary_differential
    (hV : Module.Finite ℂ V)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV (τ.comp i))
    (hσ : IsSmoothLocallyFinite (I := IM) σ)
    (T : IntertwiningMap τ (coind i σ)) (X : GroupLieAlgebra IM M) (v : V) :
    (Complex.I • smoothLocallyFiniteDifferential hσ X)
        (coinducedIntertwiningEquiv i τ σ T v) =
      coinducedIntertwiningEquiv i τ σ T
        (imaginaryFiniteRepresentationDifferential hV (τ.comp i) hτ X v) := by
  simp only [imaginaryFiniteRepresentationDifferential_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (fun y : Y ↦ Complex.I • y)
    (smoothLocallyFiniteDifferential_natural_of_finite hV hτ hσ
      (coinducedIntertwiningEquiv i τ σ T) X v).symm

end ClassicalFPP.CompactSections
