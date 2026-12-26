import ClassicalFPP.CompactInducedLieAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

open Representation Langlands.RealCoveringGroups
open scoped Manifold TensorProduct

namespace ClassicalFPP.CompactSections

private local instance actionReal (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W

private local instance actionTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

variable {C K E H A B U V : Type*} [Group C] [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

private local instance partGroup (ρ : Representation ℂ K V) :
    AddCommGroup (smoothLocallyFinitePart IK ρ).toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- The evaluation formula in Lemma 3.6. The inducing differential is the
sum of the Levi action and the normalized scalar character. The vector
a(Y) − b(Z) is the decomposition of the noncompact tangent vector. -/
theorem normalized_compact_picture_evaluation
    (i : C →* K) (ρ : Representation ℂ C V) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A)
    (δ : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
    (hΓ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ Γ)
    (T : τ.IntertwiningMap (smoothLocallyFinitePart IK (coind i ρ)).toRepresentation)
    (Y : B) (Z : GroupLieAlgebra IK K) (σm : Module.End ℂ V) (ν ρP : ℂ)
    (hδ : ∀ v, δ (1 ⊗ₜ[ℝ] Y) v = σm v + (ν + ρP) • v) (u : U) :
    (Γ (1 ⊗ₜ[ℝ] (a Y - b Z)) (T u)).val.val 1 =
      -(T (finiteRepresentationDifferential inferInstance τ hτ Z u)).val.val 1 +
        σm ((T u).val.val 1) + (ν + ρP) • ((T u).val.val 1) := by
  rw [compactInducedLieAction_evaluation i ρ τ hτ α a b δ Γ hΓ T Y Z u, hδ]
  abel

end ClassicalFPP.CompactSections
