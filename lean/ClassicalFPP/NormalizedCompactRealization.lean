import SharedGK.Modules.Basic
import ClassicalFPP.NormalizedInducingSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.NormalizedParabolic

variable {EG HG EB HB EK HK EM HM G M A Y : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  (B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  [Group M] [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [Module.Finite ℂ Y]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M Y)
  (ρ : A →ₗ[ℝ] ℂ)

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction identifies every normalized parameter with the same actual compact space,
without requiring a discrete compact inducing group or an extension of its fibre to K. -/
theorem exists_compactRealization
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hm : ContMDiff IB IM ∞ m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hδ : IsSmoothFiniteRepresentation (I := IM) inferInstance δ)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k) :
    let C := B.comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype
      (δ.comp (m.comp (K.subtype.subgroupComap B)))
    ∀ ν : A →ₗ[ℝ] ℂ,
      let P := principalSeries IG B K m logA δ ρ ν
      ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
        (∀ f u, (e f).val.val u = f.val.val (u : G)) ∧
        ∀ F g, (e.symm F).val.val g =
          Complex.exp ((ν + ρ) (logA (b g)).toAdd) • δ (m (b g)) (F.val.val (k g)) := by
  intro C Q ν P
  have h := exists_equiv_smoothFiniteCoinduced_restriction IG B K IB IK
    (inducing m logA δ ρ ν) hi b k hBK hb hk
      (contMDiff_inducing_action IB IM m logA δ ρ ν hm hlog hδ)
  rw [inducing_comp m logA δ ρ ν (K.subtype.subgroupComap B) hlogM] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, fun F g ↦ ?_⟩
  have hf (u : K) : (e.symm F).val.val (u : G) = F.val.val u := by
    simpa only [e.apply_symm_apply] using (he (e.symm F) u).symm
  calc
    (e.symm F).val.val g =
        inducing m logA δ ρ ν (b g) ((e.symm F).val.val (k g : G)) := by
      exact (congrArg (e.symm F).val.val (hBK g).symm).trans
        ((e.symm F).val.property (b g) (k g : G))
    _ = _ := by rw [hf, inducing_apply]; rfl

end ClassicalFPP.NormalizedParabolic
