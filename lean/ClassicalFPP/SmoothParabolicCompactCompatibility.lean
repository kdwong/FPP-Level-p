import SharedGK.Modules.Basic
import ClassicalFPP.RetainedNormalizedParabolicCompactCompatibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance compatibleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance compatibleTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {P L M C EP EL EM EC HP HL HM HC V : Type*}
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [CompleteSpace EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [CompleteSpace EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  [ChartedSpace HL L] [LieGroup IL ∞ L]
  [Group M] [TopologicalSpace M] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [ChartedSpace HM M] [LieGroup IM ∞ M]
  [Group C] [TopologicalSpace C] [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HC C] [LieGroup IC ∞ C]
  [AddCommGroup V] [Module ℂ V]

/-- Compact compatibility of normalized induction uses the smooth differential and covariance, without finite generation. -/
theorem normalizedInducingCompactCompatibility_of_differential
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (k : M →* L) (hk : ContMDiff IM IL ∞ k)
    (i : C →* M) (hi : ContMDiff IC IM ∞ i)
    (j : C →* P) (hj : ContMDiff IC IP ∞ j) (hcomm : p.comp j = k.comp i)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχC : χ.comp j = 1)
    (ρ : Representation ℂ M V) (hρ : IsSmoothLocallyFinite (I := IM) ρ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hD : ∀ Z, σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IM) (J := IL) k Z) =
      smoothLocallyFiniteDifferential hρ Z)
    (hCov : ∀ m X v, ρ m (σ X v) =
      σ (complexifiedGroupAdjoint (I := IL) k m X) (ρ m v)) :
    let ρC := ρ.comp i
    let hρC := hρ.comp i hi
    let δ := normalizedParabolicInducingLieAction p hp χ hχ σ
    (∀ Z, δ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IC) (J := IP) j Z) =
      smoothLocallyFiniteDifferential hρC Z) ∧
    (∀ c Y v, δ (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IP) (j c) Y) (ρC c v) =
      ρC c (δ (1 ⊗ₜ[ℝ] Y) v)) := by
  intro ρC hρC δ
  let dp := LieGroups.homLieDifferential (I := IP) (J := IL) p
  let dj := LieGroups.homLieDifferential (I := IC) (J := IP) j
  let dk := LieGroups.homLieDifferential (I := IM) (J := IL) k
  let di := LieGroups.homLieDifferential (I := IC) (J := IM) i
  have hDcomm (Z : GroupLieAlgebra IC C) : dp (dj Z) = dk (di Z) := by
    have h₁ := LieGroups.homLieDifferential_comp j p hj hp
    have h₂ := LieGroups.homLieDifferential_comp i k hi hk
    rw [hcomm] at h₁
    exact DFunLike.congr_fun (h₁.symm.trans h₂) Z
  constructor
  · intro Z
    apply LinearMap.ext
    intro v
    change normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] dj Z) v =
      smoothLocallyFiniteDifferential hρC Z v
    rw [normalizedParabolicInducingLieAction_real_apply,
      scalarCharacterLieDifferential_eq_zero_of_comp_eq_one χ hχ j hj hχC,
      zero_smul, add_zero, hDcomm]
    change σ (1 ⊗ₜ[ℝ] dk (di Z)) v = smoothLocallyFiniteDifferential hρC Z v
    rw [smoothLocallyFiniteDifferential_comp_hom hρ i hi, hD]
  · intro c Y v
    have hpoint : p (j c) = k (i c) := DFunLike.congr_fun hcomm c
    have hAd : dp (LieGroups.lieAdjoint (I := IP) (j c) Y) =
        LieGroups.lieAdjoint (I := IL) (k (i c)) (dp Y) := by
      have hh := LieGroups.homLieDifferential_adjoint p hp (j c) Y
      rw [hpoint] at hh
      exact hh
    have hcov := hCov (i c) (1 ⊗ₜ[ℝ] dp Y) v
    rw [complexifiedGroupAdjoint_tmul] at hcov
    change normalizedParabolicInducingLieAction p hp χ hχ σ
        (1 ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IP) (j c) Y) (ρ (i c) v) =
      ρ (i c) (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] Y) v)
    rw [normalizedParabolicInducingLieAction_real_apply, normalizedParabolicInducingLieAction_real_apply,
      hAd, scalarCharacterLieDifferential_adjoint, map_add, map_smul, ← hcov]

end ClassicalFPP.NormalizedParabolic
