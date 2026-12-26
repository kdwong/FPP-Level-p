import ClassicalFPP.WeightedParabolicTangent

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open scoped Manifold ContDiff

namespace ClassicalFPP.MatrixNormalization

section ProductDifferential

variable {G H G' H' E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H]
  [Group G'] [TopologicalSpace G'] [ChartedSpace E' G']
  [Group H'] [TopologicalSpace H'] [ChartedSpace F' H']

private theorem productDifferential_apply
    (u : G →* G') (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ u)
    (v : H →* H') (hv : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ v)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (Y : GroupLieAlgebra 𝓘(ℝ, F) H) :
    LieGroups.homLieDifferential (I := 𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (J := 𝓘(ℝ, E').prod 𝓘(ℝ, F')) (u.prodMap v) (X,Y) =
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E')) u X,
        LieGroups.homLieDifferential (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F')) v Y) := by
  change (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E').prod 𝓘(ℝ, F'))
    (Prod.map u v) (1,1)) (X,Y) = _
  rw [mfderiv_prodMap (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
  rfl

end ProductDifferential

section TangentSpan

variable {A C P K H EA EC EP EK EH : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [Group A] [TopologicalSpace A] [ChartedSpace EA A]
  [Group C] [TopologicalSpace C] [ChartedSpace EC C]
  [Group P] [TopologicalSpace P] [ChartedSpace EP P]
  [Group K] [TopologicalSpace K] [ChartedSpace EK K]
  [Group H] [TopologicalSpace H] [ChartedSpace EH H]

local notation "I_A" => 𝓘(ℝ, EA)
local notation "I_C" => 𝓘(ℝ, EC)
local notation "I_P" => 𝓘(ℝ, EP)
local notation "I_K" => 𝓘(ℝ, EK)
local notation "I_H" => 𝓘(ℝ, EH)

/-- A tangent spanning identity persists after adjoining a full first factor. -/
theorem surjective_productParabolicCompact_tangentSum
    (p : P →* H) (hp : ContMDiff I_P I_H ∞ p)
    (q : C →* A) (hq : ContMDiff I_C I_A ∞ q)
    (k : K →* H) (hk : ContMDiff I_K I_H ∞ k)
    (hs : Function.Surjective
      ((LieGroups.homLieDifferential (I := I_P) (J := I_H) p).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := I_K) (J := I_H) k).toLinearMap)) :
    Function.Surjective
      ((LieGroups.homLieDifferential (I := (I_A).prod I_P) (J := (I_A).prod I_H)
        ((MonoidHom.id A).prodMap p)).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := (I_C).prod I_K) (J := (I_A).prod I_H)
          (q.prodMap k)).toLinearMap) := by
  rintro ⟨X,Y⟩
  obtain ⟨⟨U,V⟩, hUV⟩ := hs Y
  refine ⟨((X,U),(0,V)), ?_⟩
  change LieGroups.homLieDifferential (I := (I_A).prod I_P) (J := (I_A).prod I_H)
      ((MonoidHom.id A).prodMap p) (X,U) +
    LieGroups.homLieDifferential (I := (I_C).prod I_K) (J := (I_A).prod I_H)
      (q.prodMap k) (0,V) = (X,Y)
  rw [productDifferential_apply _ contMDiff_id _ hp,
    productDifferential_apply _ hq _ hk, LieGroups.homLieDifferential_id,
    ContinuousLinearMap.id_apply, map_zero]
  exact Prod.ext (add_zero X) hUV

end TangentSpan

end ClassicalFPP.MatrixNormalization
