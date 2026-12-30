import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry

/-! Monotonicity of the sum of the images of subgroup differentials. -/

noncomputable section
open scoped ContDiff Manifold
namespace Langlands.RealCoveringGroups

variable {G EG EB EP EK : Type*}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  (P K B : Subgroup G)
  [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
  [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P]
  [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]

local notation "Chart" F:arg => 𝓘(ℝ, F)

/-- If the tangent spaces of two subgroups span the ambient Lie algebra,
the same holds after enlarging the first subgroup. -/
theorem surjective_parabolicCompactTangentSum_of_le
    (hBP : B ≤ P)
    (hP : ContMDiff (Chart EP) (Chart EG) ∞ P.subtype)
    (hBK : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.coprod
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap))
    : Function.Surjective ((LieGroups.homLieDifferential (I := Chart EP) (J := Chart EG) P.subtype).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap) := by
  let i : B →* P := Subgroup.inclusion hBP
  have hi : ContMDiff (Chart EB) (Chart EP) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (continuous_subtype_val.subtype_mk _)
  have hc := LieGroups.homLieDifferential_comp i P.subtype hi hP
  intro Z
  obtain ⟨⟨X, Y⟩, h⟩ := hBK Z
  refine ⟨(LieGroups.homLieDifferential (I := Chart EB) (J := Chart EP) i X, Y), ?_⟩
  exact (congrArg (fun U ↦ U +
    LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype Y)
      (DFunLike.congr_fun hc.symm X)).trans h

end Langlands.RealCoveringGroups
