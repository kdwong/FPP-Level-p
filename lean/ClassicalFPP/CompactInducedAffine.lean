import ClassicalFPP.CompactInducedLieAction

/-! Affine dependence of the inducing and compact Lie actions. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactSections

private local instance actionReal (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance actionTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {C K E H A B V : Type*} [Group C] [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℂ V]

private local instance partGroup (ρ : Representation ℂ K V) :
    AddCommGroup (smoothLocallyFinitePart IK ρ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- An affine relation on the inducing differentials gives the same
relation on the ambient actions in the fixed compact realization.
The assertion applies to arbitrary smooth locally finite induction. -/
theorem compactInducedLieAction_affine
    (i : C →* K) (ρ : Representation ℂ C V)
    (α : Representation ℂ K (ℂ ⊗[ℝ] A))
    (a : B →ₗ[ℝ] A) (b : GroupLieAlgebra IK K →ₗ[ℝ] A) (hs : Function.Surjective (a.coprod b))
    (δ₀ δ₁ δv : (ℂ ⊗[ℝ] B) →ₗ[ℂ] Module.End ℂ V)
    (Γ₀ Γ₁ Γv : (ℂ ⊗[ℝ] A) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule)
    (h₀ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ₀ Γ₀)
    (h₁ : IsCompactInducedLieAction (IK := IK) i ρ α a b δ₁ Γ₁)
    (hv : IsCompactInducedLieAction (IK := IK) i ρ α a b δv Γv)
    (v : ℂ) (hδ : ∀ Y, δv (1 ⊗ₜ[ℝ] Y) = δ₀ (1 ⊗ₜ[ℝ] Y) +
      v • (δ₁ (1 ⊗ₜ[ℝ] Y) - δ₀ (1 ⊗ₜ[ℝ] Y))) :
    Γv = Γ₀ + v • (Γ₁ - Γ₀) := by
  apply compactInducedLieAction_unique i ρ α a b δv Γv _ hs hv
  refine ⟨?_, ?_, ?_⟩
  · intro k X f
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul]
    rw [h₀.1, h₁.1]
  · intro Z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, h₀.2.1, h₁.2.1,
      sub_self, smul_zero, add_zero]
  · intro Y f
    rw [hδ]
    change (Γ₀ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 +
      v • ((Γ₁ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 - (Γ₀ (1 ⊗ₜ[ℝ] a Y) f).val.val 1) =
        (δ₀ (1 ⊗ₜ[ℝ] Y)) (f.val.val 1) +
          v • ((δ₁ (1 ⊗ₜ[ℝ] Y)) (f.val.val 1) - (δ₀ (1 ⊗ₜ[ℝ] Y)) (f.val.val 1))
    rw [h₀.2.2, h₁.2.2]

end ClassicalFPP.CompactSections
