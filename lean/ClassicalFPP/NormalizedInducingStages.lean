import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicParameterDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P Q L EP EQ EL V : Type*}
  [Group P] [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P]
  [Group Q] [TopologicalSpace Q] [T2Space Q]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [CompleteSpace EQ] [FiniteDimensional ℝ EQ]
  [ChartedSpace EQ Q] [LieGroup 𝓘(ℝ, EQ) ∞ Q]
  [Group L] [TopologicalSpace L] [T2Space L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL] [FiniteDimensional ℝ EL]
  [ChartedSpace EL L] [LieGroup 𝓘(ℝ, EL) ∞ L]
  [AddCommGroup V] [Module ℂ V]

local notation "Iₚ" => 𝓘(ℝ, EP)
local notation "I_Q" => 𝓘(ℝ, EQ)
local notation "Iₗ" => 𝓘(ℝ, EL)
local notation "𝔭" => GroupLieAlgebra Iₚ P
local notation "𝔩" => GroupLieAlgebra Iₗ L

private theorem scalarDifferential_mul (χ ψ : P →* ℂˣ)
    (hχ : ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ χ) (hψ : ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ ψ) (X : 𝔭) :
    scalarCharacterLieDifferential (χ * ψ) (hχ.mul hψ) X =
      scalarCharacterLieDifferential χ hχ X + scalarCharacterLieDifferential ψ hψ X := by
  have hm := (scalarCharacter_exp_hasDerivAt χ hχ X).mul
    (scalarCharacter_exp_hasDerivAt ψ hψ X)
  have hp := scalarCharacter_exp_hasDerivAt (χ * ψ) (hχ.mul hψ) X
  simpa only [zero_smul, lieGroupExp_zero, map_one, Units.val_one, mul_one, one_mul]
    using hp.unique hm

private theorem scalarDifferential_comp (p : P →* Q) (hp : ContMDiff Iₚ I_Q ∞ p)
    (ψ : Q →* ℂˣ) (hψ : ContMDiff I_Q 𝓘(ℝ, ℂ) ∞ ψ) (X : 𝔭) :
    scalarCharacterLieDifferential (ψ.comp p) (hψ.comp hp) X =
      scalarCharacterLieDifferential ψ hψ
        (LieGroups.homLieDifferential (I := Iₚ) (J := I_Q) p X) :=
  congrArg LieGroups.unitsLieAlgebraEquiv
    (DFunLike.congr_fun (LieGroups.homLieDifferential_comp p ψ hp hψ) X)

private theorem normalizedInducingStages_real
    (p : P →* Q) (hp : ContMDiff Iₚ I_Q ∞ p)
    (q : Q →* L) (hq : ContMDiff I_Q Iₗ ∞ q)
    (χ : P →* ℂˣ) (hχ : ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ χ)
    (ψ : Q →* ℂˣ) (hψ : ContMDiff I_Q 𝓘(ℝ, ℂ) ∞ ψ)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V) (X : 𝔭) (v : V) :
    normalizedParabolicInducingLieAction (IP := Iₚ) (IL := Iₗ) (V := V) (q.comp p) (hq.comp hp)
      (χ * ψ.comp p) (hχ.mul (hψ.comp hp)) σ (1 ⊗ₜ[ℝ] X) v =
    normalizedParabolicInducingLieAction (IP := Iₚ) (IL := I_Q) (V := V) p hp χ hχ
      (normalizedParabolicInducingLieAction (IP := I_Q) (IL := Iₗ) (V := V) q hq ψ hψ σ)
        (1 ⊗ₜ[ℝ] X) v := by
  rw [normalizedParabolicInducingLieAction_real_apply,
    normalizedParabolicInducingLieAction_real_apply,
    normalizedParabolicInducingLieAction_real_apply]
  rw [DFunLike.congr_fun (LieGroups.homLieDifferential_comp p q hp hq) X,
    scalarDifferential_mul χ (ψ.comp p) hχ (hψ.comp hp), scalarDifferential_comp p hp ψ hψ]
  simp only [add_smul, ContinuousLinearMap.comp_apply]
  abel

/-- Normalized inducing Lie actions are transitive for arbitrary coefficient spaces. -/
theorem normalizedInducingLieAction_comp
    (p : P →* Q) (hp : ContMDiff Iₚ I_Q ∞ p)
    (q : Q →* L) (hq : ContMDiff I_Q Iₗ ∞ q)
    (χ : P →* ℂˣ) (hχ : ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ χ)
    (ψ : Q →* ℂˣ) (hψ : ContMDiff I_Q 𝓘(ℝ, ℂ) ∞ ψ)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V) :
    normalizedParabolicInducingLieAction (IP := Iₚ) (IL := Iₗ) (V := V) (q.comp p) (hq.comp hp)
      (χ * ψ.comp p) (hχ.mul (hψ.comp hp)) σ =
    normalizedParabolicInducingLieAction (IP := Iₚ) (IL := I_Q) (V := V) p hp χ hχ
      (normalizedParabolicInducingLieAction (IP := I_Q) (IL := Iₗ) (V := V) q hq ψ hψ σ) := by
  apply DFunLike.ext
  intro X
  apply LinearMap.ext
  intro v
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact congrArg (z • ·) (normalizedInducingStages_real p hp q hq χ hχ ψ hψ σ X v)

end ClassicalFPP.NormalizedParabolic
