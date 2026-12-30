import SharedGK.Modules.Basic
import ClassicalFPP.NormalizedInducingStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R P Q L ER EP EQ EL U V : Type*}
  [Group R] [TopologicalSpace R] [NormedAddCommGroup ER] [NormedSpace ℝ ER]
  [CompleteSpace ER] [ChartedSpace ER R] [LieGroup 𝓘(ℝ, ER) ∞ R]
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [CompleteSpace EP] [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P]
  [Group Q] [TopologicalSpace Q] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [CompleteSpace EQ] [ChartedSpace EQ Q] [LieGroup 𝓘(ℝ, EQ) ∞ Q]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [CompleteSpace EL] [ChartedSpace EL L] [LieGroup 𝓘(ℝ, EL) ∞ L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

local notation "I_R" => 𝓘(ℝ, ER)
local notation "I_P" => 𝓘(ℝ, EP)
local notation "I_Q" => 𝓘(ℝ, EQ)
local notation "I_L" => 𝓘(ℝ, EL)
local notation "𝔯" => GroupLieAlgebra I_R R
local notation "𝔮" => GroupLieAlgebra I_Q Q
local notation "𝔩" => GroupLieAlgebra I_L L

/-- Evaluation on the intermediate parabolic intertwines the normalized inducing actions. -/
theorem normalizedInducingEvaluation_real
    (j : R →* P) (hj : ContMDiff I_R I_P ∞ j)
    (p : P →* L) (hp : ContMDiff I_P I_L ∞ p)
    (r : R →* Q) (hr : ContMDiff I_R I_Q ∞ r)
    (i : Q →* L) (hi : ContMDiff I_Q I_L ∞ i)
    (hpi : p.comp j = i.comp r)
    (χ : P →* ℂˣ) (hχ : ContMDiff I_P 𝓘(ℝ, ℂ) ∞ χ)
    (τ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ U)
    (η : (ℂ ⊗[ℝ] 𝔮) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : U →ₗ[ℂ] V)
    (hF : ∀ Y u, F (τ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_Q) (J := I_L) i Y) u) = η (1 ⊗ₜ[ℝ] Y) (F u))
    (X : 𝔯) (u : U) :
    F (normalizedParabolicInducingLieAction (IP := I_P) (IL := I_L) p hp χ hχ τ
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := I_R) (J := I_P) j X) u) =
      normalizedParabolicInducingLieAction (IP := I_R) (IL := I_Q) r hr
        (χ.comp j) (hχ.comp hj) η (1 ⊗ₜ[ℝ] X) (F u) := by
  have hd : LieGroups.homLieDifferential (I := I_P) (J := I_L) p
      (LieGroups.homLieDifferential (I := I_R) (J := I_P) j X) =
      LieGroups.homLieDifferential (I := I_Q) (J := I_L) i
        (LieGroups.homLieDifferential (I := I_R) (J := I_Q) r X) := by
    have h₁ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp j p hj hp) X
    have h₂ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp r i hr hi) X
    rw [hpi] at h₁
    exact h₁.symm.trans h₂
  have hs : scalarCharacterLieDifferential χ hχ
      (LieGroups.homLieDifferential (I := I_R) (J := I_P) j X) =
      scalarCharacterLieDifferential (χ.comp j) (hχ.comp hj) X :=
    (congrArg LieGroups.unitsLieAlgebraEquiv
      (DFunLike.congr_fun (LieGroups.homLieDifferential_comp j χ hj hχ) X)).symm
  rw [normalizedParabolicInducingLieAction_real_apply,
    normalizedParabolicInducingLieAction_real_apply, map_add, map_smul, hd, hF, hs]

/-- The same evaluation identity holds on the full complexified fine parabolic Lie algebra. -/
theorem normalizedInducingEvaluation
    (j : R →* P) (hj : ContMDiff I_R I_P ∞ j)
    (p : P →* L) (hp : ContMDiff I_P I_L ∞ p)
    (r : R →* Q) (hr : ContMDiff I_R I_Q ∞ r)
    (i : Q →* L) (hi : ContMDiff I_Q I_L ∞ i)
    (hpi : p.comp j = i.comp r)
    (χ : P →* ℂˣ) (hχ : ContMDiff I_P 𝓘(ℝ, ℂ) ∞ χ)
    (τ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ U)
    (η : (ℂ ⊗[ℝ] 𝔮) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : U →ₗ[ℂ] V)
    (hF : ∀ Y u, F (τ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_Q) (J := I_L) i Y) u) = η (1 ⊗ₜ[ℝ] Y) (F u))
    (X : ℂ ⊗[ℝ] 𝔯) (u : U) :
    F (normalizedParabolicInducingLieAction (IP := I_P) (IL := I_L) p hp χ hχ τ
      ((LieGroups.homLieDifferential (I := I_R) (J := I_P) j).toLinearMap.baseChange ℂ X) u) =
      normalizedParabolicInducingLieAction (IP := I_R) (IL := I_Q) r hr
        (χ.comp j) (hχ.comp hj) η X (F u) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz]
    simp only [map_smul, LinearMap.smul_apply, LinearMap.baseChange_tmul]
    exact congrArg (z • ·) (normalizedInducingEvaluation_real j hj p hp r hr i hi hpi χ hχ τ η F hF X u)

end ClassicalFPP.NormalizedParabolic
