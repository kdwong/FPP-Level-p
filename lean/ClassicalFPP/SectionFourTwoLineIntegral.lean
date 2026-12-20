import ClassicalFPP.SectionFourTwoLineBorel
import ClassicalFPP.SectionFourSignLieIntegral
import ClassicalFPP.SectionFourTwoLineRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection

/-! The actual real two-line principal series: coordinate interchange,
odd or even normalization, and full complex Lie intertwining. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator LieGroup SpecialOrthogonalCayley

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "D" => LieGroups.unitsLieAlgebraEquiv (A := M₂)

local instance twoLineIntegralTriangularComplete : CompleteSpace ↥T₂ :=
  FiniteDimensional.complete ℝ _
local instance twoLineIntegralBorelAtlas : ChartedSpace ↥T₂ B₂ :=
  typeAUpperTriangularChartedSpace
local instance twoLineIntegralBorelLieGroup : LieGroup I_B ∞ B₂ :=
  lieGroup_typeAUpperTriangular
local instance twoLineIntegralOrthogonalAtlas : ChartedSpace ↥O₂ K₂ :=
  typeAOrthogonalChartedSpace 0
local instance twoLineIntegralOrthogonalLieGroup : LieGroup I_K ∞ K₂ :=
  lieGroup_typeAOrthogonal 0

def twoLinePositiveRoot : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun a := a 0 - a 1
  map_add' a b := by simp; ring
  map_smul' c a := by simp; ring

def twoLineParameter (x y : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun a := (x : ℂ) * (a 0 : ℂ) + (y : ℂ) * (a 1 : ℂ)
  map_add' a b := by simp; ring
  map_smul' c a := by simp; ring

/-- The actual split logarithm is trivial on the original compact
intersection; this is derived from its diagonal sign matrices. -/
theorem twoLine_log_trivial_on_compact_intersection :
    (typeAUpperTriangularLog (J := Fin 2)).comp ((K₂).subtype.subgroupComap B₂) = 1 := by
  apply MonoidHom.ext
  intro c
  change Multiplicative.ofAdd (fun i : Fin 2 ↦ Real.log (c.val.val.val i i)) =
    Multiplicative.ofAdd (0 : Fin 2 → ℝ)
  apply congrArg Multiplicative.ofAdd
  funext i
  change Real.log (c.val.val.val i i) = 0
  have hm : c.val.val ∈ (B₂) ⊓ (K₂) := ⟨c.property, c.val.property⟩
  have hs := ((mem_typeATriangularOrthogonalInf_iff c.val.val).mp hm).2 i
  rcases mul_self_eq_one_iff.mp hs with he | he <;> simp [he]

variable {M W : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]

/-- For the original real two-line principal series, interchanging the
two exponents gives a constructed normalized intertwiner for the full
complex Lie algebra. All Borel and rotation identities are proved here. -/
theorem exists_twoLine_normalized_Lie_integral
    (m : B₂ →* M) (hm : Continuous m) (δ : Representation ℂ M W)
    (μ₀ : Representation ℂ K₂ W)
    (hres : δ.comp (m.comp ((K₂).subtype.subgroupComap B₂)) =
      μ₀.comp ((B₂).comap (K₂).subtype).subtype)
    (x y : ℝ) (hs : 0 < x - y) (κ : ℝ) (hκ : κ = 0 ∨ κ = 1)
    (hweights : ∀ v : W, ∃ p n : W, v = p + n ∧
      (∀ t : ℝ, μ₀ (twoLineCompactRotation t) p =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • p) ∧
      ∀ t : ℝ, μ₀ (twoLineCompactRotation t) n =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • n) :
    let P := normalizedPrincipalSeries I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter x y)
    let Q := normalizedPrincipalSeries I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter y x)
    let dP := normalizedPrincipalSeriesLieAction I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter x y)
    let dQ := normalizedPrincipalSeriesLieAction I_G B₂ K₂ m typeAUpperTriangularLog δ
      {twoLinePositiveRoot} (twoLineParameter y x)
    ∃ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K₂), (T f).val.val (u : G₂) =
        (centeredSineKernelMoment (x-y) κ)⁻¹ • μ₀ (twoLineCompactRotation (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (x-y-1) : ℝ) : ℂ) •
            f.val.val ((twoLineCompactRotation t * u : K₂) : G₂))) ∧
      (∀ (f : P.toSubmodule) (g : Q.toSubmodule) (v : W),
        (∀ u : K₂, f.val.val (u : G₂) = μ₀ u v) →
        (∀ u : K₂, g.val.val (u : G₂) = μ₀ u v) → T f = g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I_G G₂) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  intro P Q dP dQ
  classical
  obtain ⟨b, k, hb, hk, hBK⟩ := exists_typeASmoothTriangularOrthogonalFactors (0 : Fin 2)
  obtain ⟨φ, hΦ, hdΦ, hmatrix, hr⟩ :=
    exists_typeAGeneralLinearPlaneDifferential (0 : Fin 2) twoLinePlaneIndex
  change IsNormalizedRootRotation (IG := I_G) (IK := I_K) (K₂).subtype φ twoLineCompactRotation at hr
  have hH : D (φ sl2H) = !![1, 0; 0, -1] := by
    rw [hmatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoLinePlaneIndex, sl2H, SpecialLinear.val_singleSubSingle, Matrix.single]
  have hE : D (φ sl2E) = !![0, 1; 0, 0] := by
    rw [hmatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoLinePlaneIndex, sl2E, SpecialLinear.val_single, Matrix.single]
  have hYH : mfderiv I_B I_G (B₂).subtype 1 twoLineCartanTangent = φ sl2H :=
    (D).injective (twoLineCartanTangent_matrix.trans hH.symm)
  have hYE : mfderiv I_B I_G (B₂).subtype 1 twoLineUpperTangent = φ sl2E :=
    (D).injective (twoLineUpperTangent_matrix.trans hE.symm)
  let C₀ : Submodule ℝ (GroupLieAlgebra I_B B₂) := ℝ ∙ twoLineCentralTangent
  have hspan (Y : GroupLieAlgebra I_B B₂) :
      ∃ (a c : ℝ) (Z N : GroupLieAlgebra I_B B₂), Z ∈ C₀ ∧ N ∈ (⊥ : Submodule ℝ _) ∧
        Y = a • twoLineCartanTangent + c • twoLineUpperTangent + Z + N := by
    let X : M₂ := twoLineBorelCoordinates Y
    refine ⟨(X 0 0 - X 1 1)/2, X 0 1, ((X 0 0 + X 1 1)/2) • twoLineCentralTangent,
      0, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), by simp, ?_⟩
    simpa only [add_zero] using twoLineBorel_tangent_decomposition Y
  have hfix : ∀ Z ∈ C₀, ∀ t : ℝ, LieGroups.lieAdjoint (I := I_G) (twoLineCompactRotation t : G₂)
      (mfderiv I_B I_G (B₂).subtype 1 Z) = mfderiv I_B I_G (B₂).subtype 1 Z := by
    intro Z hZ t
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    simpa only [map_smul] using congrArg (fun X ↦ c • X)
      (twoLineCentralTangent_adjoint_fixed (twoLineCompactRotation t : G₂))
  have hpres : ∀ Z ∈ (⊥ : Submodule ℝ (GroupLieAlgebra I_B B₂)), ∀ t : ℝ,
      ∃ Y : GroupLieAlgebra I_B B₂,
        LieGroups.lieAdjoint (I := I_G) (twoLineCompactRotation t : G₂)
          (mfderiv I_B I_G (B₂).subtype 1 Z) = mfderiv I_B I_G (B₂).subtype 1 Y ∧
        mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ) (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1 Y = 0 := by
    intro Z hZ t
    have hz : Z = 0 := hZ
    subst Z
    refine ⟨0, ?_, map_zero _⟩
    have hd : mfderiv I_B I_G (B₂).subtype 1 (0 : GroupLieAlgebra I_B B₂) = 0 := map_zero _
    rw [hd]
    exact map_zero _
  have hlogN : ∀ Z ∈ (⊥ : Submodule ℝ (GroupLieAlgebra I_B B₂)),
      mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ) (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1 Z = 0 := by
    intro Z hZ
    have hz : Z = 0 := hZ
    simp [hz]
  have hparamC : ∀ Z ∈ C₀,
      twoLineParameter x y (mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ)
        (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1 Z) =
      twoLineParameter y x (mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ)
        (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1 Z) := by
    intro Z hZ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    rw [map_smul, twoLineBorel_log_differentials.2.2, map_smul, map_smul]
    congr 1
    simp only [twoLineParameter, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_one, mul_one]
    exact add_comm _ _
  have hπ : twoLineCompactRotation Real.pi ∈ (B₂).comap (K₂).subtype :=
    typeAPlaneRotation_pi_mem_upperTriangular twoLinePlaneIndex
  have hconj : ∀ c : (B₂).comap (K₂).subtype,
      (∀ t : ℝ, twoLineCompactRotation t * (c : K₂) = (c : K₂) * twoLineCompactRotation t) ∨
      (∀ t : ℝ, twoLineCompactRotation t * (c : K₂) = (c : K₂) * twoLineCompactRotation (-t)) := by
    intro c
    by_cases he : c.val.val.val 0 0 = c.val.val.val 1 1
    · left
      intro t
      have hh := typeAPlaneRotation_mul_diagonalSign twoLinePlaneIndex c t
      change twoLineCompactRotation t * (c : K₂) = (c : K₂) *
        twoLineCompactRotation (if c.val.val.val 0 0 = c.val.val.val 1 1 then t else -t) at hh
      rwa [if_pos he] at hh
    · right
      intro t
      have hh := typeAPlaneRotation_mul_diagonalSign twoLinePlaneIndex c t
      change twoLineCompactRotation t * (c : K₂) = (c : K₂) *
        twoLineCompactRotation (if c.val.val.val 0 0 = c.val.val.val 1 1 then t else -t) at hh
      rwa [if_neg he] at hh
  have hC : centeredSineKernelMoment (x-y) κ ≠ 0 := by
    rcases hκ with rfl | rfl
    · exact centeredSineKernelMoment_ne_zero hs (by norm_num)
    · rw [centeredSineKernelMoment_eq]
      exact mul_ne_zero (Complex.exp_ne_zero _) (firstOdd_rankOne_fourier_moments hs).1
  apply exists_signPrincipal_normalized_Lie_integral (B₂) (K₂) m typeAUpperTriangularLog
    hm contMDiff_typeAUpperTriangularLog δ μ₀ twoLine_log_trivial_on_compact_intersection hres
    b k hBK hb hk {twoLinePositiveRoot} φ twoLineCompactRotation hr
    (typeAGeneralLinearPlaneInclusion twoLinePlaneIndex) hΦ hdΦ hπ hconj hs hC hweights
    (twoLineParameter x y) (twoLineParameter y x) twoLineCartanTangent twoLineUpperTangent
    hYH hYE C₀ ⊥ hspan hfix hpres hlogN twoLineBorel_log_differentials.2.1 hparamC
    (surjective_typeATriangularOrthogonal_tangentSum (0 : Fin 2))
  · simp only [Finset.sum_singleton]
    rw [twoLineBorel_log_differentials.1]
    norm_num [twoLineParameter, twoLinePositiveRoot]
    push_cast
    ring
  · simp only [Finset.sum_singleton]
    rw [twoLineBorel_log_differentials.1]
    norm_num [twoLineParameter, twoLinePositiveRoot]
    push_cast
    ring

end ClassicalFPP.SectionFour
