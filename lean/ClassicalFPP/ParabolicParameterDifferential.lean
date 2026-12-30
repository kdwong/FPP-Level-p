import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicParameterCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative
import Mathlib.Tactic.Module

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing

private local instance parameterDifferentialRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP A : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem scalarCharacterLieDifferential_eq_mvfderiv (χ : P →* ℂˣ)
    (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (X : GroupLieAlgebra IP P) :
    scalarCharacterLieDifferential χ hχ X = mvfderiv IP (fun p ↦ (χ p : ℂ)) 1 X := by
  change LieGroups.lieAlgebraModelEquiv (LieGroups.homLieDifferential χ X) = _
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hu := DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := ℂ))
    (LieGroups.homLieDifferential χ X)
  have h := mfderiv_comp_apply_of_eq (x := (1 : P))
    (f := χ) (g := (Units.val : ℂˣ → ℂ))
    ((Units.contMDiff_val (𝕜 := ℝ) (R := ℂ) (n := ∞)).mdifferentiableAt (by simp))
    (hχ.mdifferentiableAt (by simp)) (χ.map_one) X
  exact hu.trans h.symm

theorem normalizedParameterDifferential_apply
    (κ : P →* ℂˣ) (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd))
    (ν : A →ₗ[ℝ] ℂ) (X : GroupLieAlgebra IP P)
    [FiniteDimensional ℝ EP] [BoundarylessManifold IP P] [T2Space P] :
    scalarCharacterLieDifferential (normalizedParameterCharacter κ logA ν)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) X =
        scalarCharacterLieDifferential κ hκ X + ν (mvfderiv IP (fun p ↦ (logA p).toAdd) 1 X) := by
  rw [scalarCharacterLieDifferential_eq_mvfderiv _
    (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν),
    scalarCharacterLieDifferential_eq_mvfderiv κ hκ]
  have hκv := Units.contMDiff_val.comp hκ
  have hzero : (logA (1 : P)).toAdd = 0 := by rw [map_one]; rfl
  have he : (fun p ↦ (normalizedParameterCharacter κ logA ν p : ℂ)) =
      (fun p ↦ Complex.exp (ν (logA p).toAdd) * (κ p : ℂ)) := by
    funext p
    change (κ p : ℂ) * Complex.exp (ν (logA p).toAdd) = _
    exact mul_comm _ _
  rw [he]
  have h := normalized_exponential_mfderiv_affine IP ν (0 : A →ₗ[ℝ] ℂ)
    (fun p ↦ (logA p).toAdd) (fun p ↦ (κ p : ℂ)) (1 : P)
    (hlog.mdifferentiableAt (by simp)) (hκv.mdifferentiableAt (by simp)) hzero X 0
  simpa only [zero_smul, add_zero, zero_mul, map_one, Units.val_one, mul_one] using h

theorem normalizedParameterDifferential_affine
    (κ : P →* ℂˣ) (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd))
    (ν η : A →ₗ[ℝ] ℂ) (z : ℂ) (X : GroupLieAlgebra IP P)
    [FiniteDimensional ℝ EP] [BoundarylessManifold IP P] [T2Space P] :
    let d (μ : A →ₗ[ℝ] ℂ) := scalarCharacterLieDifferential (normalizedParameterCharacter κ logA μ)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog μ)
    d (ν + z • η) X = d ν X + z * (d (ν + η) X - d ν X) := by
  intro d
  simp only [d, normalizedParameterDifferential_apply κ hκ logA hlog, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

variable {L EL HL V : Type*} [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℝ EP] [BoundarylessManifold IP P] [T2Space P]

theorem normalizedInducing_affine_real_apply
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (κ : P →* ℂˣ) (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun x ↦ (logA x).toAdd))
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν η : A →ₗ[ℝ] ℂ) (z : ℂ) (Y : GroupLieAlgebra IP P) (v : V) :
    let δ (μ : A →ₗ[ℝ] ℂ) := normalizedParabolicInducingLieAction p hp
      (normalizedParameterCharacter κ logA μ)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog μ) σ
    δ (ν + z • η) (1 ⊗ₜ[ℝ] Y) v = δ ν (1 ⊗ₜ[ℝ] Y) v +
      z • (δ (ν + η) (1 ⊗ₜ[ℝ] Y) v - δ ν (1 ⊗ₜ[ℝ] Y) v) := by
  intro δ
  simp only [δ, normalizedParabolicInducingLieAction_real_apply]
  rw [normalizedParameterDifferential_affine κ hκ logA hlog ν η z Y]
  module

end ClassicalFPP.NormalizedParabolic
