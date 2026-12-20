import ClassicalFPP.SectionFourTwoLineIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalSeriesRankOneEvaluation

/-! Injectivity on the full detecting multiplicity space of the original
real two-line principal series, for the constructed Lie intertwiner. -/

noncomputable section
open Matrix Module Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator LieGroup SpecialOrthogonalCayley

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G₂" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "B₂" => typeAUpperTriangularSubgroup (Fin 2)
local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "T₂" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : Fin 2 → Fin 2)
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_G" => 𝓘(ℝ, M₂)
local notation "I_B" => 𝓘(ℝ, ↥T₂)
local notation "I_K" => 𝓘(ℝ, ↥O₂)

local instance twoLineMultiplicityTriangularComplete : CompleteSpace ↥T₂ :=
  FiniteDimensional.complete ℝ _
local instance twoLineMultiplicityBorelAtlas : ChartedSpace ↥T₂ B₂ := typeAUpperTriangularChartedSpace
local instance twoLineMultiplicityBorelLieGroup : LieGroup I_B ∞ B₂ := lieGroup_typeAUpperTriangular
local instance twoLineMultiplicityOrthogonalAtlas : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace 0
local instance twoLineMultiplicityOrthogonalLieGroup : LieGroup I_K ∞ K₂ := lieGroup_typeAOrthogonal 0

local instance twoLineSourceReal (U : Type*) [AddCommGroup U] [Module ℂ U] : Module ℝ U :=
  Module.restrictScalars ℝ ℂ U
local instance twoLineSourceTower (U : Type*) [AddCommGroup U] [Module ℂ U] : IsScalarTower ℝ ℂ U :=
  IsScalarTower.restrictScalars ℝ ℂ U

variable {M W U : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
  [AddCommGroup U] [Module ℂ U]
  (m : B₂ →* M) (δ : Representation ℂ M W)

local notation "P[" x "," y "]" => normalizedPrincipalSeries I_G B₂ K₂ m
  typeAUpperTriangularLog δ {twoLinePositiveRoot} (twoLineParameter x y)

def twoLinePrincipalCoefficient (x y : ℝ) (τ : Representation ℂ K₂ U)
    (F : τ.IntertwiningMap (P[x,y]).toRepresentation) : U →ₗ[ℂ] W where
  toFun v := (F v).val.val 1
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

private theorem twoLinePrincipalCoefficient_orbit (x y : ℝ) (τ : Representation ℂ K₂ U)
    (F : τ.IntertwiningMap (P[x,y]).toRepresentation) (u : K₂) (v : U) :
    (F v).val.val (u : G₂) = twoLinePrincipalCoefficient m δ x y τ F (τ u v) := by
  have h := F.isIntertwining τ (P[x,y]).toRepresentation u v
  have he := congrArg (fun f : (P[x,y]).toSubmodule ↦ f.val.val (1 : G₂)) h
  change (F (τ u v)).val.val 1 = (F v).val.val (1 * (u : G₂)) at he
  change (F v).val.val (u : G₂) = (F (τ u v)).val.val 1
  simpa only [one_mul] using he.symm

/-- The literal original principal-series kernel is injective on every
full detecting multiplicity of actual rotation level at most two. -/
theorem twoLinePrincipalIntegral_multiplicity_injective
    (μ₀ : Representation ℂ K₂ W) (x y : ℝ) (hs : 1 < x-y)
    (κ : ℝ) (hκ : κ = 0 ∨ κ = 1)
    (hU : Module.Finite ℂ U) (τ : Representation ℂ K₂ U)
    (hτ : IsSmoothFiniteRepresentation (I := I_K) hU τ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hU τ hτ
      (rootCompactGenerator (I := I_K) twoLineCompactRotation twoLineCompactRotation_geometry.2.1)).HasEigenvalue z → ‖z‖ ≤ 2)
    (T : (P[x,y]).toRepresentation.IntertwiningMap (P[y,x]).toRepresentation)
    (hT : ∀ (f : (P[x,y]).toSubmodule) (u : K₂), (T f).val.val (u : G₂) =
      (centeredSineKernelMoment (x-y) κ)⁻¹ • μ₀ (twoLineCompactRotation (-(Real.pi / 2)))
        (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (x-y-1) : ℝ) : ℂ) •
          f.val.val ((twoLineCompactRotation t * u : K₂) : G₂))) :
    Function.Injective (fun F : τ.IntertwiningMap (P[x,y]).toRepresentation ↦ T.comp F) := by
  have hC : centeredSineKernelMoment (x-y) κ ≠ 0 := by
    rcases hκ with rfl | rfl
    · exact centeredSineKernelMoment_ne_zero (by linarith) (by norm_num)
    · rw [centeredSineKernelMoment_eq]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (firstOdd_rankOne_fourier_moments (by linarith : 0 < x-y)).1
  have hinj := periodic_level_two_rankOne_integral_injective hU τ hτ
    twoLineCompactRotation twoLineCompactRotation_geometry.1 twoLineCompactRotation_geometry.2.1
    twoLineCompactRotation_geometry.2.2.1 twoLineCompactRotation_geometry.2.2.2 hlevel μ₀ κ hs hC
  intro F G he
  change T.comp F = T.comp G at he
  have hev (L : τ.IntertwiningMap (P[x,y]).toRepresentation) (v : U) :
      ((T.comp L) v).val.val (1 : G₂) = rankOneMultiplicityIntegral twoLineCompactRotation τ μ₀ κ
        (x-y) (twoLinePrincipalCoefficient m δ x y τ L) v :=
    normalizedPrincipalSeries_rankOne_integral_evaluation I_G B₂ K₂ m typeAUpperTriangularLog
      δ {twoLinePositiveRoot} (twoLineParameter x y) (twoLineParameter y x) τ μ₀
      twoLineCompactRotation κ (x-y) T L (twoLinePrincipalCoefficient m δ x y τ L)
      (fun _ ↦ rfl) hT v
  have hc : twoLinePrincipalCoefficient m δ x y τ F = twoLinePrincipalCoefficient m δ x y τ G := by
    apply hinj
    funext v
    change rankOneMultiplicityIntegral twoLineCompactRotation τ μ₀ κ (x-y)
      (twoLinePrincipalCoefficient m δ x y τ F) v =
      rankOneMultiplicityIntegral twoLineCompactRotation τ μ₀ κ (x-y)
        (twoLinePrincipalCoefficient m δ x y τ G) v
    rw [← hev F v, ← hev G v, he]
  obtain ⟨b, k, _, _, hBK⟩ := exists_typeASmoothTriangularOrthogonalFactors (0 : Fin 2)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (F v).val.val g = (G v).val.val g
  rw [← hBK g]
  change (F v).val.val ((B₂).subtype (b g) * (k g : G₂)) =
    (G v).val.val ((B₂).subtype (b g) * (k g : G₂))
  rw [(F v).val.property, (G v).val.property]
  congr 1
  rw [twoLinePrincipalCoefficient_orbit m δ x y τ F, twoLinePrincipalCoefficient_orbit m δ x y τ G]
  exact LinearMap.congr_fun hc (τ (k g) v)

/-- The actual coordinate-interchange operator is constructed, normalized,
intertwines the full complex Lie algebra, and is injective on the entire
detecting multiplicity space above the threshold one. -/
theorem exists_twoLine_normalized_intertwiner_injective
    (hm : Continuous m) (μ₀ : Representation ℂ K₂ W)
    (hres : δ.comp (m.comp ((K₂).subtype.subgroupComap B₂)) =
      μ₀.comp ((B₂).comap (K₂).subtype).subtype)
    (x y : ℝ) (hs : 1 < x-y) (κ : ℝ) (hκ : κ = 0 ∨ κ = 1)
    (hweights : ∀ v : W, ∃ p n : W, v = p + n ∧
      (∀ t : ℝ, μ₀ (twoLineCompactRotation t) p =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • p) ∧
      ∀ t : ℝ, μ₀ (twoLineCompactRotation t) n =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • n)
    (hU : Module.Finite ℂ U) (τ : Representation ℂ K₂ U)
    (hτ : IsSmoothFiniteRepresentation (I := I_K) hU τ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hU τ hτ
      (rootCompactGenerator (I := I_K) twoLineCompactRotation twoLineCompactRotation_geometry.2.1)).HasEigenvalue z → ‖z‖ ≤ 2) :
    let dP := normalizedPrincipalSeriesLieAction I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter x y)
    let dQ := normalizedPrincipalSeriesLieAction I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter y x)
    ∃ T : (P[x,y]).toRepresentation.IntertwiningMap (P[y,x]).toRepresentation,
      (∀ (f : (P[x,y]).toSubmodule) (u : K₂), (T f).val.val (u : G₂) =
        (centeredSineKernelMoment (x-y) κ)⁻¹ • μ₀ (twoLineCompactRotation (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (x-y-1) : ℝ) : ℂ) •
            f.val.val ((twoLineCompactRotation t * u : K₂) : G₂))) ∧
      (∀ (f : (P[x,y]).toSubmodule) (g : (P[y,x]).toSubmodule) (v : W),
        (∀ u : K₂, f.val.val (u : G₂) = μ₀ u v) →
        (∀ u : K₂, g.val.val (u : G₂) = μ₀ u v) → T f = g) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I_G G₂) (f : (P[x,y]).toSubmodule),
        T (dP X f) = dQ X (T f)) ∧
      Function.Injective (fun F : τ.IntertwiningMap (P[x,y]).toRepresentation ↦ T.comp F) := by
  intro dP dQ
  obtain ⟨T, hT, hnorm, hLie⟩ := exists_twoLine_normalized_Lie_integral
    m hm δ μ₀ hres x y (by linarith : 0 < x-y) κ hκ hweights
  exact ⟨T, hT, hnorm, hLie,
    twoLinePrincipalIntegral_multiplicity_injective m δ μ₀ x y hs κ hκ hU τ hτ hlevel T hT⟩

end ClassicalFPP.SectionFour
