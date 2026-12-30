import ClassicalFPP.SectionFourPlaneSignedFibre
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential

/-!
# Smooth local finiteness under scalar character twists

A smooth character twist preserves smooth local finiteness. Each vector
remains in the same finite-dimensional invariant subspace; the action on
that subspace is the original smooth action multiplied by the smooth
character.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A smooth scalar character twist preserves smooth local finiteness. -/
theorem isSmoothLocallyFinite_scalarCharacterTwist
    (χ : K →* ℂˣ)
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)))
    (ρ : Representation ℂ K V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    IsSmoothLocallyFinite (I := I) (scalarCharacterTwist χ ρ) := by
  intro v
  obtain ⟨S, hv, hS, hSmooth⟩ := hρ v
  let S' : Subrepresentation (scalarCharacterTwist χ ρ) :=
    ⟨S.toSubmodule, fun g w hw =>
      S.toSubmodule.smul_mem (χ g : ℂ) (S.apply_mem_toSubmodule g hw)⟩
  refine ⟨S', hv, hS, ?_⟩
  have he : S'.toRepresentation = scalarCharacterTwist χ S.toRepresentation := by
    ext g w
    rfl
  rw [he]
  exact @isSmoothFiniteRepresentation_scalarCharacterTwist E H K S.toSubmodule
    _ _ _ I _ _ _ _ _ (complexModuleReal S.toSubmodule) (complexModuleScalarTower S.toSubmodule)
    χ hχ hS S.toRepresentation hSmooth

end Langlands.RealCoveringGroups
