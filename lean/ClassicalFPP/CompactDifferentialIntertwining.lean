import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000

open Representation Langlands.RealCoveringGroups
open scoped Manifold

namespace ClassicalFPP.CompactSections

private local instance differentialReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := canonicalComplexRealModule X

private local instance differentialTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := canonicalComplexScalarTower X

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

/-- Intertwining of the actual orbit differentials, with canonical restriction of scalars. -/
def IntertwinesSmoothDifferentials
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hτ : IsSmoothLocallyFinite (I := I) τ)
    (F : ρ.IntertwiningMap τ) : Prop :=
  ∀ (X : GroupLieAlgebra I K) (v : V),
    F (smoothLocallyFiniteDifferential (I := I) hρ X v) =
      smoothLocallyFiniteDifferential (I := I) hτ X (F v)

theorem intertwinesSmoothDifferentials
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hτ : IsSmoothLocallyFinite (I := I) τ)
    (F : ρ.IntertwiningMap τ) : IntertwinesSmoothDifferentials hρ hτ F :=
  smoothLocallyFiniteDifferential_natural hρ hτ F

end ClassicalFPP.CompactSections
