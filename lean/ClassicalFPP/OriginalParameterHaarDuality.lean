import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.OriginalParameterCompactAction
import ClassicalFPP.NormalizedMixedInducing
import ClassicalFPP.RetainedParabolicCompactPreservesUnitarity
import ClassicalFPP.RetainedCompactHaarMeasure

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

open Representation MeasureTheory Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing

local instance oppositeParameterModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance oppositeParameterScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance oppositeParameterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)

local instance oppositeParameterTangentFiniteDimensional {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable {G EG EB EP EK EC L EL M EM V R : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [CompleteSpace EK]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [AddCommGroup V] [Module ℂ V]
  (B P K : Subgroup G)
  [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] [SecondCountableTopology K]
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
set_option maxHeartbeats 2400000 in
/-- All normalized parameters share the original compact space and a single Haar form,
with mixed infinitesimal invariance at opposite parameters. The inducing space is arbitrary. -/
theorem exists_parameterCompactActions_commonHaar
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
    (hlogC : logA.comp (inclusionP P K) = 1)

    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ (realLieAction σ) b)
    [LieAlgebra.IsKilling ℝ 𝔏[EG,G]]
    (θ : 𝔏[EG,G] ≃ₗ⁅ℝ⁆ 𝔏[EG,G]) (hθ : IsCartanInvolution θ)
    (hfix : ∀ Z : 𝔏[EK,K], θ (LieGroups.homLieDifferential (I := Chart EK)
      (J := Chart EG) K.subtype Z) =
      LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Z)
    (htrace : ∀ Y : 𝔏[EP,P],
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := Chart EP)) Y).re =
        LinearMap.trace ℝ 𝔏[EP,P] (LieAlgebra.ad ℝ 𝔏[EP,P] Y)) :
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
      ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂(Measure.haar : Measure K)) ∧
        H.IsSymm ∧ (∀ k v w, H (π k v) (π k w) = H v w) ∧
        ∀ ν X v w, H (realLieAction (α ν) X v) w +
          H v (realLieAction (α (oppositeParameter ν)) X w) = 0 := by
  intro ρC κ hκ δ S W _ π
  have hex := fun ν : A →ₗ[ℝ] ℂ ↦ exists_parameterCompactLieAction
    B P K hBP hP hK hC hBK r hr hri p hp k i hi hcomm ρ σ h logA hlog hlogC ν
  let α := fun ν ↦ Classical.choose (hex ν)
  have hCov := fun ν ↦ (Classical.choose_spec (hex ν)).1
  have hActK := fun ν ↦ (Classical.choose_spec (hex ν)).2.1
  have hActP := fun ν ↦ (Classical.choose_spec (hex ν)).2.2
  refine ⟨α, hCov, hActK, hActP, ?_⟩
  let : Finite P.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  let da := LieGroups.homLieHom (I := Chart EP) (J := Chart EG) P.subtype hP
  let du := LieGroups.homLieHom (I := Chart EK) (J := Chart EG) K.subtype hK
  have hai : Function.Injective da := injective_mfderiv_of_finite_ker P.subtype hP
  have hui : Function.Injective du := injective_mfderiv_of_finite_ker K.subtype hK
  have hspan : da.toLinearMap.range ⊔ du.toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod, LinearMap.range_eq_top]
    exact surjective_parabolicCompactTangentSum_of_le P K B hBP hP hBK
  obtain ⟨hGt, _, Bk, hBsymm, hBpos, hBinv⟩ :=
    exists_cartanFixed_invariant_form_and_adjoint_traces θ hθ du hui hfix
  let μ : Measure K := Measure.haar
  let : μ.IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  obtain ⟨H, hH, hsym, hHK⟩ := exists_compactInductionHaarHermitianForm
    (IK := Chart EK) (inclusionK P K) ρC μ b hb.1
  refine ⟨H, hH, hsym, hHK, ?_⟩
  intro ν
  let D₁ (Y : 𝔏[EP,P]) := δ ν (1 ⊗ₜ[ℝ] Y)
  let D₂ (Y : 𝔏[EP,P]) := δ (oppositeParameter ν) (1 ⊗ₜ[ℝ] Y)
  have hD (Y : 𝔏[EP,P]) (v w : V) : b (D₁ Y v) w + b v (D₂ Y w) =
      (LinearMap.trace ℝ 𝔏[EP,P] (LieAlgebra.ad ℝ 𝔏[EP,P] Y) : ℂ) * b v w :=
    halfModularInducing_mixed_trace p hp logA hlog σ b hb.2.2 htrace ν Y v w
  obtain ⟨Hν, hHν, _, _, hLν⟩ := exists_invariantHaarPairing_parabolicCompact_of_mixed
    P.subtype hP K.subtype hK (inclusionK P K) ρC hai hui hspan hGt Bk hBsymm hBpos hBinv
    μ r hr hri b hb.1 D₁ D₂ hD (α ν) (α (oppositeParameter ν))
    (hCov ν) (hCov (oppositeParameter ν)) (hActK ν) (hActK (oppositeParameter ν))
    (hActP ν) (hActP (oppositeParameter ν))
  have heq : Hν = H := by
    ext v w
    exact (hHν v w).trans (hH v w).symm
  rwa [heq] at hLν

end ClassicalFPP.NormalizedParabolic
