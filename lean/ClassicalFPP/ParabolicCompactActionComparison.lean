import ClassicalFPP.ParabolicCompactDerivatives
import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential

/-! Comparison with the differentiated action on genuine smooth induced sections. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P K G EP EK EG HP HK HG U V : Type*} [Group P] [Group K] [Group G]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]

variable (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
local notation "F" => smoothCompactFiniteSections (IG := IG) p k σ
local notation "𝔤" => GroupLieAlgebra IG G
local notation "dP" => (LieGroups.homLieDifferential (I := IP) (J := IG) p).toLinearMap
local notation "dK" => (LieGroups.homLieDifferential (I := IK) (J := IG) k).toLinearMap
local notation "adj[" a "]" => TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  (LieGroups.lieAdjoint (I := IG) (k a)).toLinearMap

/-- A compact intertwiner into the genuine smooth induction intertwines
the differentiated action if it has the inducing evaluation identity on
the parabolic tangent. Compact differentiation follows from smooth local
finiteness. The tangent sum and compact covariance determine the values
at every compact point, hence at every point of the group. -/
theorem smoothCompactFiniteSections_intertwines_of_parabolicEval
    (hk : ContMDiff IK IG ∞ k)
    (hfac : ∀ g : G, ∃ a : P, ∃ u : K, p a * k u = g)
    (hs : Function.Surjective ((dP).coprod dK))
    (hσ : ∀ a, Continuous (σ a : V → V))
    (ρ : Representation ℂ K U) (hρ : IsSmoothLocallyFinite (I := IK) ρ)
    (T : (ℂ ⊗[ℝ] 𝔤) →ₗ[ℂ] Module.End ℂ U)
    (hcov : ∀ a X v, ρ a (T X v) = T (adj[a] X) (ρ a v))
    (hK : ∀ Y v, T (1 ⊗ₜ[ℝ] dK Y) v = smoothLocallyFiniteDifferential hρ Y v)
    (Q : ρ.IntertwiningMap (F).toRepresentation)
    (hP : ∀ Y v, (Q (T (1 ⊗ₜ[ℝ] dP Y) v)).val.val 1 =
      (smoothCompactFiniteSectionsLieAction (I := IG) p k σ hσ
        (1 ⊗ₜ[ℝ] dP Y) (Q v)).val.val 1) :
    ∀ X v, Q (T X v) = smoothCompactFiniteSectionsLieAction (I := IG) p k σ hσ X (Q v) := by
  let D := smoothCompactFiniteSectionsLieAction (I := IG) p k σ hσ
  have hcompact (Y : GroupLieAlgebra IK K) (v : U) :
      Q (T (1 ⊗ₜ[ℝ] dK Y) v) = D (1 ⊗ₜ[ℝ] dK Y) (Q v) := by
    obtain ⟨S, hv, hfin, hs⟩ := hρ v
    have hsmooth : IsSmoothFiniteRepresentation (I := IK) hfin S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hfin S.toRepresentation hs
    let j : S.toRepresentation.IntertwiningMap ρ :=
      ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
    let x : S.toSubmodule := ⟨v, hv⟩
    rw [hK]
    change Q (smoothLocallyFiniteDifferential hρ Y (x : U)) = _
    rw [smoothLocallyFiniteDifferential_apply_of_mem hρ S hfin hsmooth Y x]
    exact smoothCompactFiniteSectionsLieAction_compact (I := IG) p k σ hk hσ
      S.toRepresentation hfin hsmooth (Q.comp j) x Y
  have he (X : ℂ ⊗[ℝ] 𝔤) (v : U) :
      (Q (T X v)).val.val 1 = (D X (Q v)).val.val 1 := by
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add X Y hX hY =>
      simp only [map_add, LinearMap.add_apply]
      change (Q (T X v)).val.val 1 + (Q (T Y v)).val.val 1 =
        (D X (Q v)).val.val 1 + (D Y (Q v)).val.val 1
      rw [hX, hY]
    | tmul z X =>
      obtain ⟨⟨Y, Z⟩, h⟩ := hs X
      change dP Y + dK Z = X at h
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] dP Y) +
          z • ((1 : ℂ) ⊗ₜ[ℝ] dK Z) := by
        rw [← h, TensorProduct.tmul_add]
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      change z • (Q (T (1 ⊗ₜ[ℝ] dP Y) v)).val.val 1 +
        z • (Q (T (1 ⊗ₜ[ℝ] dK Z) v)).val.val 1 =
          z • (D (1 ⊗ₜ[ℝ] dP Y) (Q v)).val.val 1 +
          z • (D (1 ⊗ₜ[ℝ] dK Z) (Q v)).val.val 1
      rw [hP, hcompact]
  intro X v
  have hc (u : K) : (Q (T X v)).val.val (k u) = (D X (Q v)).val.val (k u) := by
    have hcomm (w : U) : (F).toRepresentation u (Q w) = Q (ρ u w) :=
      (Q.isIntertwining ρ (F).toRepresentation u w).symm
    have hleft : (F).toRepresentation u (Q (T X v)) = Q (T (adj[u] X) (ρ u v)) :=
      (hcomm (T X v)).trans (congrArg Q (hcov u X v))
    have hright : (F).toRepresentation u (D X (Q v)) = D (adj[u] X) (Q (ρ u v)) :=
      (smoothCompactFiniteSectionsLieAction_covariant (I := IG) p k σ hσ u X (Q v)).trans
        (congrArg (D (adj[u] X)) (hcomm v))
    have hvalue := congrArg (fun f : (F).toSubmodule ↦ f.val.val 1)
      hleft
    have hvalue' := congrArg (fun f : (F).toSubmodule ↦ f.val.val 1) hright
    change (Q (T X v)).val.val (1 * k u) = _ at hvalue
    change (D X (Q v)).val.val (1 * k u) = _ at hvalue'
    simpa only [one_mul] using (hvalue.trans ((he (adj[u] X) (ρ u v)).trans hvalue'.symm))
  apply Subtype.ext
  apply Subtype.ext
  funext q
  obtain ⟨a, u, rfl⟩ := hfac q
  rw [(Q (T X v)).val.property, (D X (Q v)).val.property, hc]

end ClassicalFPP
