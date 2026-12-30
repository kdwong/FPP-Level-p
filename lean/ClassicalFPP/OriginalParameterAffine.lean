import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.OriginalParameterCompactAction
import ClassicalFPP.CompactActionUniqueness
import ClassicalFPP.ParabolicParameterDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing

local instance affineOriginalModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance affineOriginalScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance affineOriginalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)

variable {G EG EB EP EK EC L EL M EM V R : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K : Subgroup G)
  [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
  [ChartedSpace EC ↥(P ⊓ K)] [LieGroup (Chart EC) ∞ ↥(P ⊓ K)] [CompactSpace ↥(P ⊓ K)]
  [Group L] [TopologicalSpace L] [T2Space L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [FiniteDimensional ℝ EL]
  [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
  [Group M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] [LieGroup (Chart EM) ∞ M]

local notation "𝔏[" E "," H "]" => GroupLieAlgebra (Chart E) H

private abbrev inclusionP := Subgroup.inclusion (show P ⊓ K ≤ P from inf_le_left)
private abbrev inclusionK := Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual normalized compact Lie actions are affine on every complex parameter line,
without a topology or finite-dimensionality hypothesis on the inducing space. -/
theorem exists_affine_parameterCompactLieActions
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hC : ContMDiff (Chart EC) (Chart EG) ∞ (P ⊓ K).subtype)
    (hBK : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap))
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (p : P →* L) (hp : ContMDiff (Chart EP) (Chart EL) ∞ p)
    (k : M →* L) (i : ↥(P ⊓ K) →* M) (hi : ContMDiff (Chart EC) (Chart EM) ∞ i)
    (hcomm : p.comp (inclusionP P K) = k.comp i)
    (ρ : Representation ℂ M V) (σ : (ℂ ⊗[ℝ] 𝔏[EL,L]) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : SmoothCompactCompatibility (IG := Chart EL) (IK := Chart EM) k ρ σ)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff (Chart EP) (Chart A) ∞ (fun x ↦ (logA x).toAdd))
    (hlogC : logA.comp (inclusionP P K) = 1) :
    let ρC := ρ.comp i
    let κ := (halfModularCharacter : P →* ℂˣ)
    let hκ := contMDiff_halfModularCharacter (I := Chart EP)
    let δ (ν : A →ₗ[ℝ] ℂ) := normalizedParabolicInducingLieAction p hp
      (normalizedParameterCharacter κ logA ν)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) σ
    let S := smoothLocallyFinitePart (Chart EK) (coind (inclusionK P K) ρC)
    let W := S.toSubmodule
    let _ : AddCommGroup W := Submodule.addCommGroup (R := ℂ) (M := coindV (inclusionK P K) ρC) W
    let π := S.toRepresentation
    ∃ α : (A →ₗ[ℝ] ℂ) → ((ℂ ⊗[ℝ] 𝔏[EG,G]) →ₗ⁅ℂ⁆ Module.End ℂ W),
      (∀ ν u X (f : W), π u (α ν X f) =
        α ν (complexifiedGroupAdjoint (I := Chart EG) K.subtype u X) (π u f)) ∧
      (∀ ν (Z : 𝔏[EK,K]),
        α ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z) =
          smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
            (I := Chart EK) (coind (inclusionK P K) ρC)) Z) ∧
      (∀ ν (Y : 𝔏[EP,P]) (f : W),
        (α ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype Y) f).val.val 1 =
          δ ν (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) ∧
      ∀ (ν η : A →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] 𝔏[EG,G]),
        α (ν + z • η) X = α ν X + z • (α (ν + η) X - α ν X) := by
  intro ρC κ hκ δ S W _ π
  have hex := fun ν : A →ₗ[ℝ] ℂ ↦ exists_parameterCompactLieAction
    B P K hBP hP hK hC hBK r hr hri p hp k i hi hcomm ρ σ h logA hlog hlogC ν
  let α := fun ν ↦ Classical.choose (hex ν)
  have hCov := fun ν ↦ (Classical.choose_spec (hex ν)).1
  have hActK := fun ν ↦ (Classical.choose_spec (hex ν)).2.1
  have hActP := fun ν ↦ (Classical.choose_spec (hex ν)).2.2
  refine ⟨α, hCov, hActK, hActP, ?_⟩
  let da := (LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype).toLinearMap
  let du := (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap
  have hspan : Function.Surjective (da.coprod du) :=
    surjective_parabolicCompactTangentSum_of_le P K B hBP hP hBK
  have hAff := CompactSections.covariantAction_affine_of_real_span (inclusionK P K) ρC S
    (fun u X ↦ complexifiedGroupAdjoint (I := Chart EG) K.subtype u X) da du hspan
    (fun ν ↦ (α ν).toLinearMap) hCov
  have ha : ∀ (ν η : A →ₗ[ℝ] ℂ) (z : ℂ) Y (f : W), (α (ν + z • η) (1 ⊗ₜ[ℝ] da Y) f).val.val 1 =
      (α ν (1 ⊗ₜ[ℝ] da Y) f).val.val 1 + z •
        ((α (ν + η) (1 ⊗ₜ[ℝ] da Y) f).val.val 1 - (α ν (1 ⊗ₜ[ℝ] da Y) f).val.val 1) := by
    intro ν η z Y f
    have he (μ : A →ₗ[ℝ] ℂ) :
        (α μ (1 ⊗ₜ[ℝ] da Y) f).val.val 1 = δ μ (1 ⊗ₜ[ℝ] Y) (f.val.val 1) :=
      hActP μ Y f
    rw [he (ν + z • η), he ν, he (ν + η)]
    exact normalizedInducing_affine_real_apply p hp κ hκ logA hlog σ ν η z Y (f.val.val 1)
  have hb : ∀ (ν η : A →ₗ[ℝ] ℂ) (z : ℂ) Y (f : W), (α (ν + z • η) (1 ⊗ₜ[ℝ] du Y) f).val.val 1 =
      (α ν (1 ⊗ₜ[ℝ] du Y) f).val.val 1 + z •
        ((α (ν + η) (1 ⊗ₜ[ℝ] du Y) f).val.val 1 - (α ν (1 ⊗ₜ[ℝ] du Y) f).val.val 1) := by
    intro ν η z Y f
    have he (μ : A →ₗ[ℝ] ℂ) : α μ (1 ⊗ₜ[ℝ] du Y) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind (inclusionK P K) ρC)) Y := hActK μ Y
    rw [he (ν + z • η), he ν, he (ν + η)]
    simp
  intro ν η z X
  exact congrArg (fun T : (ℂ ⊗[ℝ] 𝔏[EG,G]) →ₗ[ℂ] Module.End ℂ W ↦ T X)
    (hAff ha hb ν η z)

end ClassicalFPP.NormalizedParabolic
