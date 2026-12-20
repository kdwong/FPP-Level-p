import ClassicalFPP.SectionThreeRankOneFourier
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
import Mathlib.Tactic.Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

open LieAlgebra Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The complex raising vector relative to H, the upper root vector E,
and the compact generator Z = E − F. -/
def rankOneRaisingRoot {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g) : ℂ ⊗[ℝ] g :=
  (1 / 2 : ℂ) • (1 ⊗ₜ[ℝ] φ sl2H) +
    Complex.I • (1 ⊗ₜ[ℝ] φ sl2E) -
      (Complex.I / 2) • (1 ⊗ₜ[ℝ] normalizedRootGenerator φ)

/-- Right differentiation by the compact root generator is ordinary
differentiation along the actual normalized rotation. -/
theorem rootRotation_right_differential_eq_deriv
    {EG HG EK HK G K V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : K →* G) (hi : ContMDiff IK IG ∞ i)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G → V) (hf : ContMDiff IG 𝓘(ℝ, V) ∞ f) (t : ℝ) :
    rightTranslationDerivative IG (normalizedRootGenerator φ) f (i (r t)) =
      deriv (fun s : ℝ ↦ f (i (r s))) t := by
  let F : ℝ → V := fun s ↦ f (i (r s))
  let q : G → V := fun h ↦ f (i (r t) * h)
  have hq : ContMDiff IG 𝓘(ℝ, V) ∞ q := hf.comp contMDiff_mul_left
  have hrG : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun s ↦ i (r s)) := hi.comp hr.1
  have hr₀ : i (r 0) = (1 : G) := by rw [hr.2.1, map_one]
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hq.mdifferentiableAt (x := (1 : G)) (by simp))
    (hrG.mdifferentiableAt (x := (0 : ℝ)) (by simp)) hr₀ (1 : ℝ)
  have hfun : q ∘ (fun s : ℝ ↦ i (r s)) = fun s : ℝ ↦ F (s + t) := by
    funext s
    dsimp only [q, F, Function.comp_apply]
    rw [add_comm s t, hr.2.2.1, map_mul]
  rw [hfun, hr.2.2.2] at hchain
  have hF : ContDiff ℝ ∞ F := (hf.comp hrG).contDiff
  have hFt : HasDerivAt F (deriv F t) t :=
    (hF.differentiable (by simp) t).hasDerivAt
  have hshift : HasDerivAt (fun s : ℝ ↦ F (s + t)) (deriv F t) 0 :=
    HasDerivAt.comp_add_const (0 : ℝ) t (by simpa only [zero_add] using hFt)
  have hshiftMF :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ ↦ F (s + t)) 0 (1 : ℝ) = deriv F t := by
    have h := DFunLike.congr_fun hshift.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ ↦ F (s + t)) 0 (1 : ℝ) =
      (1 : ℝ) • deriv F t at h
    simpa only [one_smul] using h
  change mfderiv IG 𝓘(ℝ, V) q (1 : G) (normalizedRootGenerator φ) = deriv F t
  exact hchain.symm.trans hshiftMF

section PrincipalSeries

variable {E H EB HB EK HK G A M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] [TopologicalSpace M] [DiscreteTopology M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
  (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
  [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
  [ChartedSpace HK K] [LieGroup IK ∞ K]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (hK : ContMDiff IK I ∞ (K.subtype : K → G))
  (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
  (δ : Representation ℂ M V)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
  (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I G)
  (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := I) (IK := IK) K.subtype φ r)
  (Φ : RealCoveringGroup.RealSL 2 →* G)
  (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
  (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X))
  (YH YE : GroupLieAlgebra IB B)
  (hYH : mfderiv IB I B.subtype 1 YH = φ sl2H)
  (hYE : mfderiv IB I B.subtype 1 YE = φ sl2E)
  (hlogE : mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE = 0)
  (u : ℂ)
  (hparam : (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
    (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) = u + 1)

local notation "P" => normalizedPrincipalSeries I B K m logA δ roots ν
local notation "d" => normalizedPrincipalSeriesLieAction I B K m logA δ roots ν

private local instance principalSeriesAddGroup : AddCommGroup (P).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

include hB hK hm hlog hr hΦ hdΦ hYH hYE hlogE hparam in
/-- The three real rank-one differentials on the original normalized
principal series. The discrete inducing representation is retained, so the
calculation includes both parity characters. -/
theorem normalized_rank_one_action_formulas (f : (P).toSubmodule) (t : ℝ) :
    let F : ℝ → V := fun s ↦ f.val.val (r s : G)
    (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G) =
      ((u + 1) * (Real.cos (2 * t) : ℂ)) • F t +
        (Real.sin (2 * t) : ℂ) • deriv F t ∧
    (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G) =
      (((u + 1) / 2) * (Real.sin (2 * t) : ℂ)) • F t +
        (Real.sin t : ℂ) ^ 2 • deriv F t ∧
    (d (1 ⊗ₜ[ℝ] normalizedRootGenerator φ) f).val.val (r t : G) = deriv F t := by
  dsimp only
  let F : ℝ → V := fun s ↦ f.val.val (r s : G)
  let L : GroupLieAlgebra I G →L[ℝ] V :=
    mfderiv I 𝓘(ℝ, V) (fun g : G ↦ f.val.val (g * (r t : G))) 1
  have hLH : L (φ sl2H) = (u + 1) • F t := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots ν f YH (r t : G)
    change L (mfderiv IB I B.subtype 1 YH) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YH) • F t at h
    rw [hYH, hparam] at h
    exact h
  have hLE : L (φ sl2E) = 0 := by
    have h := original_normalizedInducing_left_differential_of_discrete_cartan
      I B K IB hB m logA δ hm hlog roots ν f YE (r t : G)
    change L (mfderiv IB I B.subtype 1 YE) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α))
        (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 YE) • F t at h
    rw [hYE, hlogE, map_zero, zero_smul] at h
    exact h
  have hLZ : L (normalizedRootGenerator φ) = deriv F t :=
    rootRotation_left_differential_eq_scalar_deriv I IK K.subtype hK φ r hr
      f.val.val f.property.1 t
  have heval (X : GroupLieAlgebra I G) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
        rightTranslationDerivative I X f.val.val (r t : G) := by
    have h := differentiatedInducedAction_tmul_apply
      (I := I) K.subtype B.subtype (normalizedInducingRepresentation m logA δ roots ν)
      1 X f (r t : G)
    change (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (r t : G) at h
    simpa only [one_smul] using h
  have hact (X : GroupLieAlgebra I G) :
      (d (1 ⊗ₜ[ℝ] X) f).val.val (r t : G) =
        L (LieGroups.lieAdjoint (I := I) (r t : G) X) :=
    (heval X).trans (rightTranslationDerivative_eq_left_differential_adjoint I
      f.val.val f.property.1 X (r t : G))
  have hscale (a : ℝ) (v : V) : a • v = (a : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ a v).symm
  have hAd := original_rootRotation_lieAdjoint_cartan_and_upper I IK
    K.subtype hK φ r hr Φ hΦ hdΦ t
  change LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2H) =
      Real.cos (2 * t) • φ sl2H - (2 * Real.sin (2 * t)) • φ sl2E +
        Real.sin (2 * t) • normalizedRootGenerator φ ∧
    LieGroups.lieAdjoint (I := I) (r t : G) (φ sl2E) =
      (Real.sin (2 * t) / 2) • φ sl2H + Real.cos (2 * t) • φ sl2E +
        (Real.sin t) ^ 2 • normalizedRootGenerator φ at hAd
  refine ⟨?_, ?_, ?_⟩
  · rw [hact, hAd.1]
    simp only [map_add, map_sub, map_smul, hLH, hLE, hLZ, smul_zero, sub_zero,
      hscale, smul_smul]
    rw [mul_comm (Real.cos (2 * t) : ℂ)]
  · rw [hact, hAd.2]
    simp only [map_add, map_smul, hLH, hLE, hLZ, smul_zero, add_zero, hscale,
      smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
    congr 2
    ring
  · exact (heval _).trans (rootRotation_right_differential_eq_deriv
      I IK K.subtype hK φ r hr f.val.val f.property.1 t)

include hB hK hm hlog hr hΦ hdΦ hYH hYE hlogE hparam in
/-- The raising differential on the original normalized principal series,
with the original inducing representation and its parity retained. -/
theorem normalized_principal_series_raising_formula (f : (P).toSubmodule) (t : ℝ) :
    let F : ℝ → V := fun s ↦ f.val.val (r s : G)
    (d (rankOneRaisingRoot φ) f).val.val (r t : G) =
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) •
        (((u + 1) / 2) • F t - (Complex.I / 2) • deriv F t) := by
  obtain ⟨hH, hE, hZ⟩ := normalized_rank_one_action_formulas
    I B K IB IK hB hK m hm logA δ hlog roots ν φ r hr Φ hΦ hdΦ
    YH YE hYH hYE hlogE u hparam f t
  dsimp only
  rw [rankOneRaisingRoot, map_sub, map_add, map_smul, map_smul, map_smul]
  change (1 / 2 : ℂ) • (d (1 ⊗ₜ[ℝ] φ sl2H) f).val.val (r t : G) +
      Complex.I • (d (1 ⊗ₜ[ℝ] φ sl2E) f).val.val (r t : G) -
      (Complex.I / 2) • (d (1 ⊗ₜ[ℝ] normalizedRootGenerator φ) f).val.val (r t : G) = _
  rw [hH, hE, hZ]
  exact rank_one_raising_combination u t _ _

include hB hK hm hlog hr hΦ hdΦ hYH hYE hlogE hparam in
/-- The coefficient in Remark 3.8 for a circle mode in the original
normalized induced module, rather than an independently prescribed operator. -/
theorem normalized_principal_series_raising_mode
    (f : (P).toSubmodule) (j : ℤ) (v : V)
    (hf : (fun s : ℝ ↦ f.val.val (r s : G)) = rotationMode j v) (t : ℝ) :
    (d (rankOneRaisingRoot φ) f).val.val (r t : G) =
      ((u + (j : ℂ) + 1) / 2) • rotationMode (j + 2) v t := by
  have h := normalized_principal_series_raising_formula
    I B K IB IK hB hK m hm logA δ hlog roots ν φ r hr Φ hΦ hdΦ
    YH YE hYH hYE hlogE u hparam f t
  have hft (s : ℝ) : f.val.val (r s : G) = rotationMode j v s := congrFun hf s
  have h' : (d (rankOneRaisingRoot φ) f).val.val (r t : G) =
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) •
        (((u + 1) / 2) • rotationMode j v t -
          (Complex.I / 2) • deriv (rotationMode j v) t) := by
    simpa only [hf, hft] using h
  exact h'.trans (rank_one_raising_rotationMode u j v t)

/-- The original induced function is determined by its values on the
rotation when every group element is a product of a parabolic element and
such a rotation. -/
theorem rotationRestriction_injective_of_factorization
    (hcover : ∀ g : G, ∃ b : B, ∃ t : ℝ, g = (b : G) * (r t : G)) :
    Function.Injective (fun f : (P).toSubmodule ↦ fun t : ℝ ↦ f.val.val (r t : G)) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨b, t, rfl⟩ := hcover x
  change f.val.val (B.subtype b * (r t : G)) = g.val.val (B.subtype b * (r t : G))
  rw [f.val.property b (r t : G), g.val.property b (r t : G)]
  exact congrArg ((normalizedInducingRepresentation m logA δ roots ν) b) (congrFun h t)

include hB hK hm hlog hr hΦ hdΦ hYH hYE hlogE hparam in
/-- The vector identity R_u v_j = (u+j+1)v_(j+2)/2 inside the original
normalized induced module, under its parabolic-rotation factorization. -/
theorem normalized_principal_series_raising_vector
    (hcover : ∀ g : G, ∃ b : B, ∃ t : ℝ, g = (b : G) * (r t : G))
    (f fplus : (P).toSubmodule) (j : ℤ) (v : V)
    (hf : (fun s : ℝ ↦ f.val.val (r s : G)) = rotationMode j v)
    (hfplus : (fun s : ℝ ↦ fplus.val.val (r s : G)) = rotationMode (j + 2) v) :
    d (rankOneRaisingRoot φ) f = ((u + (j : ℂ) + 1) / 2) • fplus := by
  apply rotationRestriction_injective_of_factorization I B K m logA δ roots ν r hcover
  funext t
  change (d (rankOneRaisingRoot φ) f).val.val (r t : G) =
    ((u + (j : ℂ) + 1) / 2) • fplus.val.val (r t : G)
  rw [congrFun hfplus t]
  exact normalized_principal_series_raising_mode
    I B K IB IK hB hK m hm logA δ hlog roots ν φ r hr Φ hΦ hdΦ
    YH YE hYH hYE hlogE u hparam f j v hf t

end PrincipalSeries
end ClassicalFPP.SectionThree
