import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.ParabolicParameterDifferential
import Mathlib.Tactic.Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Representation Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.SectionThree

attribute [local instance] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {C K E : Type*} [Group C] [Group K] [AddCommGroup E] [Module ℂ E]

private local instance normalizedDirectionAddCommGroup
    (i : C →* K) (ρ : Representation ℂ C E) (S : Subrepresentation (coind i ρ)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

/-- For the actual normalized inducing differential, a real split
parameter displacement gives real scalar evaluation of the moving
compact action. The Levi action and the fixed modular normalization
cancel in the difference. -/
theorem normalized_parabolic_real_moving_evaluation
    {P EP HP L EL HL A g k : Type*}
    [Group P] [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP)
    [ChartedSpace HP P] [LieGroup IP ∞ P] [BoundarylessManifold IP P]
    [Group L] [TopologicalSpace L]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
    [TopologicalSpace HL] (IL : ModelWithCorners ℝ EL HL)
    [ChartedSpace HL L] [LieGroup IL ∞ L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup g] [Module ℝ g] [AddCommGroup k] [Module ℝ k]
    (i : C →* K) (ρ : Representation ℂ C E) (S : Subrepresentation (coind i ρ))
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (κ : P →* ℂˣ) (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun x ↦ (logA x).toAdd))
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ E)
    (ν η : A →ₗ[ℝ] ℂ) (hη : ∀ x, (η x).im = 0)
    (a : GroupLieAlgebra IP P →ₗ[ℝ] g) (b : k →ₗ[ℝ] g)
    (hspan : Function.Surjective (a.coprod b))
    (Γ₀ Γ₁ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hcompact : ∀ Z, Γ₁ (1 ⊗ₜ[ℝ] b Z) = Γ₀ (1 ⊗ₜ[ℝ] b Z))
    (hparabolic₀ : ∀ Y (f : S.toSubmodule),
      (Γ₀ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 =
        normalizedParabolicInducingLieAction p hp (normalizedParameterCharacter κ logA ν)
          (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) σ
          (1 ⊗ₜ[ℝ] Y) (f.val.val 1))
    (hparabolic₁ : ∀ Y (f : S.toSubmodule),
      (Γ₁ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 =
        normalizedParabolicInducingLieAction p hp (normalizedParameterCharacter κ logA (ν + η))
          (contMDiff_normalizedParameterCharacter κ hκ logA hlog (ν + η)) σ
          (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) :
    ∃ z : g → ℝ, ∀ (Y : g) (f : S.toSubmodule),
      ((Γ₁ - Γ₀) (1 ⊗ₜ[ℝ] Y) f).val.val 1 = (z Y : ℂ) • f.val.val 1 := by
  let dlog : GroupLieAlgebra IP P →ₗ[ℝ] A :=
    (mvfderiv IP (fun x ↦ (logA x).toAdd) 1).toLinearMap
  let ηP : GroupLieAlgebra IP P →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp (η.comp dlog)
  apply exists_real_moving_evaluation_of_parabolic_span i ρ S Γ₀ Γ₁ a b hspan ηP
  · intro Y f
    rw [hparabolic₁, hparabolic₀]
    rw [normalizedParabolicInducingLieAction_real_apply,
      normalizedParabolicInducingLieAction_real_apply]
    rw [normalizedParameterDifferential_apply κ hκ logA hlog (ν + η) Y,
      normalizedParameterDifferential_apply κ hκ logA hlog ν Y]
    simp only [LinearMap.add_apply]
    have hc : η (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y) =
        ((η (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y)).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hη _)
    rw [hc]
    change _ = ((η (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y)).re : ℂ) • f.val.val 1
    module
  · exact hcompact

end ClassicalFPP.SectionThree
