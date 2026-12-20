import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicNormalizationDeterminant
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Langlands.RealCoveringGroups
open scoped Manifold ContDiff ComplexConjugate

namespace ClassicalFPP.NormalizedParabolic

section Algebraic

variable {P A : Type*} [Group P] [AddCommGroup A] [Module ℝ A]

/-- The actual exponential character of the split parameter. -/
def parameterCharacter (logA : P →* Multiplicative A) (ν : A →ₗ[ℝ] ℂ) : P →* ℂˣ :=
  (({ toFun := fun a : Multiplicative A ↦ Complex.exp (ν a.toAdd)
      map_one' := by simp
      map_mul' := by intro a b; simp [Complex.exp_add] } : Multiplicative A →* ℂ).toHomUnits).comp logA

theorem parameterCharacter_apply (logA : P →* Multiplicative A) (ν : A →ₗ[ℝ] ℂ) (p : P) :
    (parameterCharacter logA ν p : ℂ) = Complex.exp (ν (logA p).toAdd) := rfl

def oppositeParameter (ν : A →ₗ[ℝ] ℂ) : A →ₗ[ℝ] ℂ :=
  -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)

theorem oppositeParameter_apply (ν : A →ₗ[ℝ] ℂ) (a : A) :
    oppositeParameter ν a = -conj (ν a) := rfl

theorem oppositeParameter_involutive (ν : A →ₗ[ℝ] ℂ) :
    oppositeParameter (oppositeParameter ν) = ν := by
  ext a
  simp [oppositeParameter_apply]

theorem parameterCharacter_comp {C : Type*} [Group C]
    (logA : P →* Multiplicative A) (ν : A →ₗ[ℝ] ℂ) (j : C →* P)
    (hlog : logA.comp j = 1) : (parameterCharacter logA ν).comp j = 1 := by
  ext c
  have hc := DFunLike.congr_fun hlog c
  change logA (j c) = 1 at hc
  simp [parameterCharacter_apply, hc]

def normalizedParameterCharacter (κ : P →* ℂˣ) (logA : P →* Multiplicative A)
    (ν : A →ₗ[ℝ] ℂ) : P →* ℂˣ := κ * parameterCharacter logA ν

theorem normalizedParameterCharacter_comp {C : Type*} [Group C]
    (κ : P →* ℂˣ) (logA : P →* Multiplicative A) (ν : A →ₗ[ℝ] ℂ) (j : C →* P)
    (hκ : κ.comp j = 1) (hlog : logA.comp j = 1) :
    (normalizedParameterCharacter κ logA ν).comp j = 1 := by
  ext c
  have h₁ := DFunLike.congr_fun hκ c
  have h₂ := DFunLike.congr_fun (parameterCharacter_comp logA ν j hlog) c
  change κ (j c) = 1 at h₁
  change parameterCharacter logA ν (j c) = 1 at h₂
  simp [normalizedParameterCharacter, h₁, h₂]

theorem parameterCharacter_pair_value (logA : P →* Multiplicative A)
    (ν : A →ₗ[ℝ] ℂ) (p : P) :
    conj (parameterCharacter logA ν p : ℂ) *
      (parameterCharacter logA (oppositeParameter ν) p : ℂ) = 1 := by
  rw [parameterCharacter_apply, parameterCharacter_apply, oppositeParameter_apply,
    ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem normalizedParameterCharacter_pair_value (κ : P →* ℂˣ)
    (logA : P →* Multiplicative A) (ν : A →ₗ[ℝ] ℂ) (p : P) :
    conj (normalizedParameterCharacter κ logA ν p : ℂ) *
      (normalizedParameterCharacter κ logA (oppositeParameter ν) p : ℂ) =
        conj (κ p : ℂ) * (κ p : ℂ) := by
  change conj ((κ p : ℂ) * (parameterCharacter logA ν p : ℂ)) *
    ((κ p : ℂ) * (parameterCharacter logA (oppositeParameter ν) p : ℂ)) = _
  rw [map_mul]
  calc
    _ = (conj (κ p : ℂ) * (κ p : ℂ)) *
        (conj (parameterCharacter logA ν p : ℂ) *
          (parameterCharacter logA (oppositeParameter ν) p : ℂ)) := by ring
    _ = _ := by rw [parameterCharacter_pair_value, mul_one]

end Algebraic

section Smooth

variable {P A EP HP : Type*} [Group P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [FiniteDimensional ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [LieGroup IP ∞ P]
  [BoundarylessManifold IP P] [T2Space P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem contMDiff_parameterCharacter (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd)) (ν : A →ₗ[ℝ] ℂ) :
    ContMDiff IP 𝓘(ℝ, ℂ) ∞ (parameterCharacter logA ν) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff IP 𝓘(ℝ, ℂ) ∞ (fun p ↦ Complex.exp (ν (logA p).toAdd))
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).contMDiff).comp
    (ν.toContinuousLinearMap.contMDiff.comp hlog)

theorem contMDiff_normalizedParameterCharacter (κ : P →* ℂˣ)
    (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ) (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd)) (ν : A →ₗ[ℝ] ℂ) :
    ContMDiff IP 𝓘(ℝ, ℂ) ∞ (normalizedParameterCharacter κ logA ν) :=
  hκ.mul (contMDiff_parameterCharacter logA hlog ν)

theorem scalarCharacter_exp (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (X : GroupLieAlgebra IP P) :
    (χ (lieGroupExp (I := IP) X) : ℂ) = Complex.exp (scalarCharacterLieDifferential χ hχ X) := by
  rw [lieGroupExp_naturality χ hχ]
  rw [units_val_lieGroupExp, Complex.exp_eq_exp_ℂ]
  rfl

theorem scalarCharacter_exp_hasDerivAt (χ : P →* ℂˣ)
    (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (X : GroupLieAlgebra IP P) :
    HasDerivAt (fun t : ℝ ↦ (χ (lieGroupExp (I := IP) (t • X)) : ℂ))
      (scalarCharacterLieDifferential χ hχ X) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (scalarCharacterLieDifferential χ hχ X)).cexp
  have hf : (fun t : ℝ ↦ (χ (lieGroupExp (I := IP) (t • X)) : ℂ)) =
      (fun t : ℝ ↦ Complex.exp (t • scalarCharacterLieDifferential χ hχ X)) := by
    funext t
    rw [scalarCharacter_exp χ hχ, map_smul]
  rw [hf]
  simpa using h

theorem normalizedParameterCharacter_pair_differential (κ : P →* ℂˣ)
    (hκ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ κ) (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun p ↦ (logA p).toAdd)) (ν : A →ₗ[ℝ] ℂ)
    (X : GroupLieAlgebra IP P) :
    conj (scalarCharacterLieDifferential (normalizedParameterCharacter κ logA ν)
      (contMDiff_normalizedParameterCharacter κ hκ logA hlog ν) X) +
      scalarCharacterLieDifferential (normalizedParameterCharacter κ logA (oppositeParameter ν))
        (contMDiff_normalizedParameterCharacter κ hκ logA hlog (oppositeParameter ν)) X =
          (((2 * (scalarCharacterLieDifferential κ hκ X).re : ℝ)) : ℂ) := by
  let χ := normalizedParameterCharacter κ logA ν
  let ψ := normalizedParameterCharacter κ logA (oppositeParameter ν)
  have hχ := contMDiff_normalizedParameterCharacter κ hκ logA hlog ν
  have hψ := contMDiff_normalizedParameterCharacter κ hκ logA hlog (oppositeParameter ν)
  have hl := (scalarCharacter_exp_hasDerivAt χ hχ X).star.mul
    (scalarCharacter_exp_hasDerivAt ψ hψ X)
  have hr := (scalarCharacter_exp_hasDerivAt κ hκ X).star.mul
    (scalarCharacter_exp_hasDerivAt κ hκ X)
  have he : (fun t : ℝ ↦ star (χ (lieGroupExp (I := IP) (t • X)) : ℂ) *
      (ψ (lieGroupExp (I := IP) (t • X)) : ℂ)) =
      (fun t : ℝ ↦ star (κ (lieGroupExp (I := IP) (t • X)) : ℂ) *
        (κ (lieGroupExp (I := IP) (t • X)) : ℂ)) :=
    funext fun t ↦ normalizedParameterCharacter_pair_value κ logA ν _
  simp only [Pi.mul_def] at hl hr
  rw [he] at hl
  have hd := hl.unique hr
  simp only [zero_smul, scalarCharacter_exp χ hχ, scalarCharacter_exp ψ hψ,
    scalarCharacter_exp κ hκ, map_zero, Complex.exp_zero, star_one, mul_one, one_mul] at hd
  have hz (z : ℂ) : star z + z = (((2 * z.re : ℝ)) : ℂ) := by
    exact (add_comm _ _).trans (Complex.add_conj z)
  exact hd.trans (hz _)

end Smooth
end ClassicalFPP.NormalizedParabolic
