import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicCompactDerivatives

/-! The underlying linear map of the differentiated action on sections. -/

noncomputable section

open Function Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P K G E H V : Type*} [Group P] [Group K] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

open private sectionsAddCommGroup sectionsLieGroup from ClassicalFPP.ParabolicCompactDerivatives
attribute [local instance] sectionsAddCommGroup sectionsLieGroup

/-- The underlying linear map of the complexified right derivative. -/
abbrev smoothSectionLinearAction (hσ : ∀ a, Continuous (σ a : V → V)) :
    (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ[ℂ] Module.End ℂ
      (smoothCompactFiniteSections (IG := I) p k σ).toSubmodule :=
  (smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ).toLinearMap

end ClassicalFPP
