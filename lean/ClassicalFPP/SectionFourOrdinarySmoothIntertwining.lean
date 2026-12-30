import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOrdinarySmoothCharts
import ClassicalFPP.ParabolicCompactActionComparison

/-! The parabolic tangent criterion for the original symplectic group. -/

noncomputable section
open Langlands.HarishChandra

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s) (mu : Fin n → ℤ)
  (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Cᵣ" => WithConv (O₀ →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom O₀
local notation "P₀" => originalSymplecticCartanPair n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

open scoped SmoothSectionInstances

variable {r : centralSplitFunctions s hs} (F : SplitFlagSmoothScheme r.val)
local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => F.originalRealParabolicInclusion hs

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left



/-- For the original real parabolic, the evaluation identity on its tangent
determines the differentiated action on every smooth, compact-finite section. -/
theorem centralOrdinary_intertwines_of_parabolicEvaluation
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (X : Representations.{0} (P₀).pairCoordinates)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (σ : Representation ℂ (pt ⟶ (PG).X) V) (hσ : ∀ a, Continuous (σ a : V → V)) :
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    let E₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let D := smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
    let dp := LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀
    ∀ j : π.IntertwiningMap W.toRepresentation,
      (∀ (Y : F.RealParabolicLie) (z : X.V),
        (j (X.action (E₁ (1 ⊗ₜ[ℝ] dp Y)) z)).val.val 1 = (D (1 ⊗ₜ[ℝ] dp Y) (j z)).val.val 1) →
      ∀ Y z, j (X.action Y z) = D (E₁.symm Y) (j z) := by
  intro π W E₁ D dp j hp
  let E₀ := realSymplecticDefiningLieEquiv n
  let A₀ := X.action.toLinearMap.comp E₁.toLinearEquiv.toLinearMap
  let dk := LieGroups.homLieDifferential (I := Chart KG) (J := Chart SpG) k₀
  let iP := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J r hr F
  let : ChartedSpace (Fin (realPointsDimension XK) → ℝ) Kᵣ := realPointsChartedSpace XK
  let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
  let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have hπ : IsSmoothLocallyFinite (I := chartK) π :=
    CompactRealPoints.isSmoothLocallyFinite A X.coaction

  have hK (Y : GroupLieAlgebra chartK Kᵣ) (z : X.V) :
      A₀ (1 ⊗ₜ[ℝ] dk Y) z = smoothLocallyFiniteDifferential hπ Y z := by
    change X.action (E₁ ((1 : ℂ) ⊗ₜ[ℝ] dk Y)) z = _
    rw [show E₁ = complexificationLieEquiv (realSymplecticDefiningLieEquiv n) from rfl,
      complexificationLieEquiv_tmul]
    have hi : realSymplecticDefiningLieEquiv n (dk Y) = originalCompactRealTangent n Y :=
      originalSymplecticCompactInclusion_differential n Y
    rw [hi]
    exact originalCompactRealTangent_action n X Y z
  have hspan : Function.Surjective (dp.toLinearMap.coprod dk.toLinearMap) := by
    intro Y
    obtain ⟨⟨V₀, U⟩, hv⟩ := centralOrdinaryParabolic_realTangent_sum hs hpos mu hmu hlen hform J (E₀ Y)
    refine ⟨(iP.symm V₀, U), E₀.injective ?_⟩
    change E₀ (dp (iP.symm V₀) + dk U) = E₀ Y
    have hp₀ : E₀ (dp (iP.symm V₀)) = (iP (iP.symm V₀)).val :=
      F.originalRealParabolicInclusion_differential hs hpos mu hmu hlen hform J hr _
    have hk₀ : E₀ (dk U) = originalCompactRealTangent n U :=
      originalSymplecticCompactInclusion_differential n U
    rw [map_add, hp₀, hk₀, iP.apply_symm_apply]
    exact hv
  have hcov (u : Kᵣ) (Y : ℂ ⊗[ℝ] GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) (z : X.V) :
      π u (A₀ Y z) =
        A₀ (complexifiedGroupAdjoint (I := Chart SpG) k₀ u Y) (π u z) := by
    change π u (X.action (E₁ Y) z) =
      X.action (E₁ (complexifiedGroupAdjoint (I := Chart SpG) k₀ u Y)) (π u z)
    rw [originalSymplecticCompactInclusion_adjoint n]
    exact X.atPoint_action (ε u).ofConv (E₁ Y) z
  have hPK (point : pt ⟶ (SpG).X) : ∃ a : pt ⟶ (PG).X, ∃ u : Kᵣ, p₀ a * k₀ u = point := by
    obtain ⟨⟨a, u⟩, h⟩ := (F.originalRealParabolicCompact_localFactorization hs).surjective point
    exact ⟨a, u, h⟩

  intro Y z
  have h := smoothCompactFiniteSections_intertwines_of_parabolicEval
    (IP := Chart PG) (IK := chartK) (IG := Chart SpG)
    p₀ k₀ σ hk hPK hspan hσ π hπ A₀ hcov hK j hp (E₁.symm Y) z
  change j (X.action (E₁ (E₁.symm Y)) z) = D (E₁.symm Y) (j z) at h
  rw [E₁.apply_symm_apply] at h
  exact h

end ClassicalFPP.SectionFour
