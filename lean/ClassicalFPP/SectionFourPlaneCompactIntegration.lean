import ClassicalFPP.SectionFourPlaneHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! Integration of the original differentiated compact action, without
assuming group invariance of a Lie submodule. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance compactIntegrationReal (U : Type*) [AddCommGroup U] [Module ℂ U] :
    Module ℝ U := Module.restrictScalars ℝ ℂ U

private local instance compactIntegrationTower (U : Type*) [AddCommGroup U] [Module ℂ U] :
    IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U

variable {E H K U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup U] [Module ℂ U]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Every invariant subspace for the actual differentiated action is
invariant under the original connected compact group. -/
theorem actualCompactLieSubmodule_invariant (hU : Module.Finite ℂ U)
    (ρ : Representation ℂ K U) (hρ : IsSmoothFiniteRepresentation (I := I) hU ρ)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ compactLie) :
    let d := (complexifiedFiniteRepresentationLieHom hU ρ hρ).comp c.symm.toLieHom
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U d
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U d
    ∀ N : LieSubmodule ℂ compactLie U, ∀ k : K, ∀ u ∈ N, ρ k u ∈ N := by
  let d := (complexifiedFiniteRepresentationLieHom hU ρ hρ).comp c.symm.toLieHom
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U d
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U d
  dsimp only
  intro N
  apply submodule_invariant_of_finiteRepresentationDifferential hU ρ hρ N.toSubmodule
  intro X u hu
  have hn : ⁅c ((1 : ℂ) ⊗ₜ[ℝ] X), u⁆ ∈ N := N.lie_mem hu
  change d (c ((1 : ℂ) ⊗ₜ[ℝ] X)) u ∈ N at hn
  simpa only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom, c.symm_apply_apply,
    complexifiedFiniteRepresentationLieHom_apply, complexifiedFiniteRepresentationDifferential_tmul,
    one_smul, LieSubmodule.mem_toSubmodule] using hn

/-- The compact subrepresentation is on the original Lie submodule,
and its finite-dimensional representation is smooth. -/
theorem actualCompactLieSubmodule_has_smooth_subrepresentation (hU : Module.Finite ℂ U)
    (ρ : Representation ℂ K U) (hρ : IsSmoothFiniteRepresentation (I := I) hU ρ)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ compactLie) :
    let d := (complexifiedFiniteRepresentationLieHom hU ρ hρ).comp c.symm.toLieHom
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U d
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U d
    ∀ N : LieSubmodule ℂ compactLie U, ∃ Q : Subrepresentation ρ,
      Q.toSubmodule = N.toSubmodule ∧ ∃ hQ : Module.Finite ℂ Q.toSubmodule,
        IsSmoothFiniteRepresentation (I := I) hQ Q.toRepresentation := by
  let d := (complexifiedFiniteRepresentationLieHom hU ρ hρ).comp c.symm.toLieHom
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U d
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U d
  let _ : Module.Finite ℂ U := hU
  dsimp only
  intro N
  let Q : Subrepresentation ρ :=
    ⟨N.toSubmodule, actualCompactLieSubmodule_invariant hU ρ hρ c N⟩
  refine ⟨Q, rfl, inferInstance, ?_⟩
  exact isSmoothFiniteRepresentation_of_injective_intertwining hU inferInstance ρ Q.toRepresentation hρ
    Q.toSubmodule.subtype Subtype.val_injective (fun _ _ ↦ rfl)

/-- Infinitesimal equivariance for the original differentials gives
equivariance for the connected compact group. -/
theorem actualCompactLieHom_intertwines {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hU : Module.Finite ℂ U) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hU ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hV σ)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ compactLie) (f : U →ₗ[ℂ] V)
    (hf : ∀ X : compactLie, ∀ u,
      f (complexifiedFiniteRepresentationLieHom hU ρ hρ (c.symm X) u) =
        complexifiedFiniteRepresentationLieHom hV σ hσ (c.symm X) (f u)) :
    ∀ k u, f (ρ k u) = σ k (f u) := by
  apply isIntertwining_of_finiteRepresentationDifferential hU hV ρ σ hρ hσ f
  intro X u
  simpa only [c.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
    complexifiedFiniteRepresentationDifferential_tmul, one_smul]
    using hf (c ((1 : ℂ) ⊗ₜ[ℝ] X)) u

end ClassicalFPP.SectionFour.RealPlane
