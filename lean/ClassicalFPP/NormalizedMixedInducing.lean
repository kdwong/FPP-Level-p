import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicParameterCharacters
import ClassicalFPP.RetainedNormalizedParabolicHermitianForm

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedMixedRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP L EL HL V : Type*}
  [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [AddCommGroup V] [Module ℂ V]

theorem normalizedInducing_mixed_characters
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ ψ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hψ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ ψ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (Y : GroupLieAlgebra IL L) v w,
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
    (X : GroupLieAlgebra IP P) (v w : V) :
    b (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) v) w +
      b v (normalizedParabolicInducingLieAction p hp ψ hψ σ (1 ⊗ₜ[ℝ] X) w) =
        (conj (scalarCharacterLieDifferential χ hχ X) + scalarCharacterLieDifferential ψ hψ X) *
          b v w := by
  let Y := LieGroups.homLieDifferential (I := IP) (J := IL) p X
  simp only [normalizedParabolicInducingLieAction_real_apply, map_add, LinearMap.add_apply,
    map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = (b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w)) +
        (conj (scalarCharacterLieDifferential χ hχ X) + scalarCharacterLieDifferential ψ hψ X) *
          b v w := by simp only [Y, RingHom.id_apply]; ring
    _ = _ := by rw [hb, zero_add]

variable [FiniteDimensional ℝ EP] [BoundarylessManifold IP P] [T2Space P]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The original opposite-parameter actions retain only twice the real normalizing differential. -/
theorem normalizedInducing_mixed_parameters
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (κ : P →* ℂˣ) (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd))
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (Y : GroupLieAlgebra IL L) v w,
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
    (ν : A →ₗ[ℝ] ℂ) (X : GroupLieAlgebra IP P) (v w : V) :
    b (normalizedParabolicInducingLieAction p hp (normalizedParameterCharacter κ logA ν)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) σ (1 ⊗ₜ[ℝ] X) v) w +
      b v (normalizedParabolicInducingLieAction p hp
        (normalizedParameterCharacter κ logA (oppositeParameter ν))
        (contMDiff_normalizedParameterCharacter κ hκ logA hlog (oppositeParameter ν)) σ
          (1 ⊗ₜ[ℝ] X) w) =
        (((2 * (scalarCharacterLieDifferential κ hκ X).re : ℝ) : ℂ) * b v w) := by
  rw [normalizedInducing_mixed_characters p hp _ _ _ _ σ b hb,
    normalizedParameterCharacter_pair_differential κ hκ logA hlog ν X]

variable [IsTopologicalGroup P] [LocallyCompactSpace P] [SecondCountableTopology P]

/-- The actual half-modular normalization gives the parabolic adjoint trace for every split parameter. -/
theorem halfModularInducing_mixed_trace
    (p : P →* L) (hp : ContMDiff IP IL ∞ p) (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd))
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (Y : GroupLieAlgebra IL L) v w,
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
    (htrace : ∀ X : GroupLieAlgebra IP P,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := IP)) X).re =
          LinearMap.trace ℝ (GroupLieAlgebra IP P) (LieAlgebra.ad ℝ (GroupLieAlgebra IP P) X))
    (ν : A →ₗ[ℝ] ℂ) (X : GroupLieAlgebra IP P) (v w : V) :
    let κ := (halfModularCharacter : P →* ℂˣ)
    let hκ := contMDiff_halfModularCharacter (I := IP)
    b (normalizedParabolicInducingLieAction p hp (normalizedParameterCharacter κ logA ν)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) σ (1 ⊗ₜ[ℝ] X) v) w +
      b v (normalizedParabolicInducingLieAction p hp
        (normalizedParameterCharacter κ logA (oppositeParameter ν))
        (contMDiff_normalizedParameterCharacter κ hκ logA hlog (oppositeParameter ν)) σ
          (1 ⊗ₜ[ℝ] X) w) =
        (LinearMap.trace ℝ (GroupLieAlgebra IP P) (LieAlgebra.ad ℝ (GroupLieAlgebra IP P) X) : ℂ) *
          b v w := by
  dsimp only
  rw [normalizedInducing_mixed_parameters p hp _ (contMDiff_halfModularCharacter (I := IP))
    logA hlog σ b hb ν X v w, htrace]

end ClassicalFPP.NormalizedParabolic
