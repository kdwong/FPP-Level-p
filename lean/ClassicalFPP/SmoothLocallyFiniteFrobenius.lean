import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart

/-! Compact Frobenius reciprocity for a possibly infinite-dimensional inducing representation. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold

set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.CompactSections

variable {E H K C U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group C]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- Evaluation at the identity gives compact Frobenius reciprocity on the
smooth locally finite part of coinduction. The inducing representation
may be infinite dimensional. -/
def smoothLocallyFiniteFrobenius (i : C →* K)
    (μ : Representation ℂ K U) (σ : Representation ℂ C V)
    (hU : Module.Finite ℂ U) (hμ : IsSmoothFiniteRepresentation (I := I) hU μ) :
    μ.IntertwiningMap (smoothLocallyFinitePart I (coind i σ)).toRepresentation ≃ₗ[ℂ]
      IntertwiningMap (μ.comp i) σ :=
  (smoothLocallyFinitePartIntertwiningEquiv (coind i σ) hU hμ).trans
    (coinducedIntertwiningEquiv i μ σ)

theorem smoothLocallyFiniteFrobenius_apply (i : C →* K)
    (μ : Representation ℂ K U) (σ : Representation ℂ C V)
    (hU : Module.Finite ℂ U) (hμ : IsSmoothFiniteRepresentation (I := I) hU μ)
    (T : μ.IntertwiningMap (smoothLocallyFinitePart I (coind i σ)).toRepresentation)
    (u : U) :
    smoothLocallyFiniteFrobenius I i μ σ hU hμ T u = (T u).val.val 1 :=
  rfl

end ClassicalFPP.CompactSections
