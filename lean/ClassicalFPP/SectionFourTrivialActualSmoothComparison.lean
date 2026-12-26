import ClassicalFPP.SectionFourSplitFlagParabolicEvaluation
import ClassicalFPP.SectionFourSplitFlagCompactFactorization
import ClassicalFPP.SectionFourSplitFlagCompactIntersection
import ClassicalFPP.ParabolicCompactActionComparison
import ClassicalFPP.SectionFourSplitFlagCompactTangentSum
import ClassicalFPP.CompactCoinductionFiniteFibre

/-! Smooth sections of the actual enlarged split standard family. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ}

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "C" => lemma47SplitCompactCoordinate c
local notation "Cᵣ" => WithConv (C →ₐ[ℝ] ℝ)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => lemma47SplitCompactRealInclusion c
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom C
local notation "P₀" => originalSymplecticCartanPair n

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (KG).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A)))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance compactSchemeSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : Smooth (XK ↘ Base) := compactSchemeSmooth
private local instance : TopologicalSpace (points ℝ XK ℝ) := realPointsTopology XK
private local instance : ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ) :=
  realPointsChartedSpace XK

variable (F : SplitFlagSmoothScheme c)

local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => realGroupHom F.parabolic.arrow
local notation "j₀" => F.compactParabolicInclusion

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

/-- A compact evaluation equivalence with the finite inducing vectors
extends to the genuine smooth sections of the real flag parabolic. -/
theorem SplitFlagSmoothScheme.exists_actualSmoothCompactEquiv_of_compact
    {U Z V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (π : Representation ℂ Kᵣ U) (ρ : Representation ℂ Cᵣ Z) (ev : U →ₗ[ℂ] Z)
    (e₀ : Representation.Equiv π (smoothLocallyFinitePart chartK (coind i₀ ρ)).toRepresentation)
    (h₀ : ∀ z u, (e₀ z).val.val u = ev (π u z))
    (σ : Representation ℂ (pt ⟶ (PG).X) V)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp (j₀)), ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun a ↦ σ a v))
    (a : IntertwiningMap ρ (σ.comp (j₀)))
    (ha : Function.Injective a) (hfin : ∀ w ∈ kFiniteVectors (σ.comp (j₀)), ∃ z, a z = w) :
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    ∃ E : Representation.Equiv π W.toRepresentation,
      ∀ z u, (E z).val.val (k₀ u) = a (ev (π u z)) := by
  intro W
  let : ChartedSpace (Fin (realPointsDimension XK) → ℝ) Kᵣ := by
    change ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ)
    exact realPointsChartedSpace XK
  have hC (x : pt ⟶ (PG).X) (u : Kᵣ) (hx : p₀ x = k₀ u) :
      ∃ z : Cᵣ, (j₀) z = x ∧ i₀ z = u := by
    obtain ⟨z, hz⟩ := (F.realCompactInclusion_range_iff u).mpr ⟨x, hx⟩
    refine ⟨z, ?_, hz⟩
    apply subgroupSchemePoints_injective (symplecticGroupScheme ℝ n) F.parabolic pt
    exact (F.compactParabolicInclusion_apply z).trans ((congrArg k₀ hz).trans hx.symm)
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  obtain ⟨eₛ, hₛ⟩ := exists_smoothCompactFinite_restriction_of_finite_inducing
    (IK := chartK) p₀ k₀ (j₀) i₀ F.compactParabolicInclusion_apply σ hC hk hσ
      F.realParabolicCompact_localFactorization
  obtain ⟨eₐ, hₐ⟩ := exists_smoothCompactCoinduction_equiv_of_contains_finite
    (IK := chartK) i₀ a ha hfin
  refine ⟨e₀.trans (eₐ.trans eₛ.symm), ?_⟩
  intro z u
  let g := eₐ (e₀ z)
  change (eₛ.symm g).val.val (k₀ u) =
    a (ev (π u z))
  calc
    _ = (eₛ (eₛ.symm g)).val.val u := (hₛ (eₛ.symm g) u).symm
    _ = g.val.val u := congrArg (fun q ↦ q.val.val u) (eₛ.apply_symm_apply g)
    _ = a ((e₀ z).val.val u) := hₐ (e₀ z) u
    _ = _ := congrArg a (h₀ z u)

/-- L₁ compact comparison with the genuine smooth sections intertwines the
original symplectic Lie actions once evaluation at the identity agrees on
the real parabolic tangent. -/
theorem SplitFlagSmoothScheme.actualSmoothCompact_intertwines
    (X : GKModule (P₀).pairCoordinates)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (σ : Representation ℂ (pt ⟶ (PG).X) V)
    (hσ : ∀ a, Continuous (σ a : V → V)) :
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
    let L₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    ∀ (Q : π.IntertwiningMap W.toRepresentation),
      (∀ (Y : F.RealParabolicLie) (v : X.V),
        (Q (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) v)).val.val 1 =
        mvfderiv (Chart PG) (fun a ↦ σ a ((Q v).val.val 1)) 1 Y) →
      ∀ Y v, Q (X.action (L₁ Y) v) =
        smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ Y (Q v) := by
  intro π W L₁ Q hQ
  let : ChartedSpace (Fin (realPointsDimension XK) → ℝ) Kᵣ := realPointsChartedSpace XK
  let : Module ℝ X.V := Module.restrictScalars ℝ ℂ X.V
  let : IsScalarTower ℝ ℂ X.V := IsScalarTower.restrictScalars ℝ ℂ X.V
  let hπ : IsSmoothLocallyFinite (I := chartK) π :=
    CompactRealPoints.isSmoothLocallyFinite (compactSymplecticCoordinateAlgebra n) X.coaction
  let T := X.action.toLinearMap.comp L₁.toLinearEquiv.toLinearMap
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have hp : ContMDiff (Chart PG) (Chart SpG) ∞ p₀ := realGroupHom_smooth F.parabolic.arrow
  have hfac (g : pt ⟶ (SpG).X) : ∃ a u, p₀ a * k₀ u = g := by
    obtain ⟨⟨a, u⟩, h⟩ := F.realParabolicCompact_localFactorization.surjective g
    exact ⟨a, u, h⟩
  have hcov (k : Kᵣ) (Y : ℂ ⊗[ℝ] GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) (v : X.V) :
      π k (T Y v) = T (complexifiedGroupAdjoint (I := Chart SpG) k₀ k Y) (π k v) := by
    change π k (X.action (L₁ Y) v) =
      X.action (L₁ (complexifiedGroupAdjoint (I := Chart SpG) k₀ k Y)) (π k v)
    rw [originalSymplecticCompactInclusion_adjoint]
    exact X.atPoint_action (ε k).ofConv (L₁ Y) v
  have hK (Y : GroupLieAlgebra chartK Kᵣ) (v : X.V) :
      T (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := chartK) (J := Chart SpG) k₀ Y) v =
        smoothLocallyFiniteDifferential hπ Y v := by
    change X.action (L₁ ((1 : ℂ) ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := chartK) (J := Chart SpG) k₀ Y)) v = _
    rw [show L₁ = complexificationLieEquiv (realSymplecticDefiningLieEquiv n) from rfl,
      complexificationLieEquiv_tmul]
    have hY : realSymplecticDefiningLieEquiv n
        (LieGroups.homLieDifferential (I := chartK) (J := Chart SpG) k₀ Y) =
          originalCompactRealTangent n Y :=
      originalSymplecticCompactInclusion_differential n Y
    rw [hY]
    exact originalCompactRealTangent_action n X Y v
  have hP (Y : F.RealParabolicLie) (v : X.V) :
      (Q (T (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀ Y) v)).val.val 1 =
      (smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart PG) (J := Chart SpG) p₀ Y)
        (Q v)).val.val 1 := by
    let f := Q v
    change (Q (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) v)).val.val 1 = _
    rw [hQ, smoothCompactFiniteSectionsLieAction_tmul_apply, one_smul, rightTranslationDerivative]
    simp only [one_mul]
    have he : f.val.val ∘ p₀ = fun a ↦ σ a (f.val.val 1) := by
      funext a
      simpa only [Function.comp_apply, mul_one] using f.val.property a 1
    have hd := mfderiv_comp_apply_of_eq (I := Chart PG) (I' := Chart SpG)
      (1 : pt ⟶ (PG).X) (f.property.1.mdifferentiableAt (x := 1) (by simp))
      (hp.mdifferentiableAt (x := 1) (by simp)) (p₀).map_one Y
    rw [he] at hd
    exact hd
  exact smoothCompactFiniteSections_intertwines_of_parabolicEval (IP := Chart PG)
    (IK := chartK) (IG := Chart SpG) p₀ k₀ σ hk hfac
    F.realParabolicCompactTangent_sum hσ π hπ T hcov hK Q hP

/-- For normalized induction, an identification of the compact-finite
inducing vectors which intertwines their normalized parabolic differential
gives an equivalence with the genuinely differentiated smooth sections. -/
theorem SplitFlagSmoothScheme.exists_actualSmoothStandardEquiv
    {J : Type} [Fintype J] (d : J → ℝ) (t : J → ℂ)
    (Z : GKModule (lemma47SplitLeviPair c))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] :
    let N := lemma47SplitNormalizedData c
    let χ := lemma47SplitDeterminantParameters c d t
    let X := (N.parameterFunctor χ (P₀).preservesBracket).obj Z
    let ev := N.parameterEvaluation (P₀).preservesBracket χ Z
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let ρ : Representation ℂ Cᵣ Z.V := (pointRepresentation Z.coaction).comp ξ
    let A₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    let p (Y : F.RealParabolicLie) := lemma47SplitRealParabolicTangent c (F.parabolicRealLieEquiv Y)
    ∀ (e₀ : Representation.Equiv π (smoothLocallyFinitePart chartK (coind i₀ ρ)).toRepresentation)
      (_he₀ : ∀ x u, (e₀ x).val.val u = ev (π u x))
      (σ : Representation ℂ (pt ⟶ (PG).X) V)
      (hσ : ∀ p, Continuous (σ p : V → V))
      (_hσsmooth : ∀ v ∈ kFiniteVectors (σ.comp (j₀)),
        ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun p ↦ σ p v))
      (a : ρ.IntertwiningMap (σ.comp (j₀)))
      (_ha : Function.Injective a) (_hfin : ∀ w ∈ kFiniteVectors (σ.comp (j₀)), ∃ z, a z = w)
      (_hact : ∀ (Y : F.RealParabolicLie) (z : Z.V),
        a (Z.action (N.parabolicData.projection (p Y)) z +
          deriv (fun r : ℝ ↦ (F.normalizationCharacter d t (F.parabolicRealExp (r • Y)) : ℂ)) 0 • z) =
          mvfderiv (Chart PG) (fun p ↦ σ p (a z)) 1 Y),
      let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
      ∃ E : Representation.Equiv π W.toRepresentation,
        (∀ x u, (E x).val.val (k₀ u) = a (ev (π u x))) ∧
        ∀ Y x, E (X.action (A₁ Y) x) =
          smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ Y (E x) := by
  intro N χ X ev π ρ A₁ p e₀ he₀ σ hσ hσsmooth a ha hfin hact W
  obtain ⟨E, hE⟩ := F.exists_actualSmoothCompactEquiv_of_compact π ρ ev e₀ he₀ σ hσsmooth a ha hfin
  have h₁ (x : X.V) : (E x).val.val 1 = a (ev x) := by
    simpa only [map_one, Module.End.one_apply] using hE x 1
  refine ⟨E, hE, F.actualSmoothCompact_intertwines X σ hσ E.toIntertwiningMap ?_⟩
  intro Y x
  change (E (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) x)).val.val 1 =
    mvfderiv (Chart PG) (fun p ↦ σ p ((E x).val.val 1)) 1 Y
  calc
    _ = a (ev (X.action (p Y).val x)) := h₁ _
    _ = a (Z.action (N.parabolicData.projection (p Y)) (ev x) +
        deriv (fun r : ℝ ↦ (F.normalizationCharacter d t (F.parabolicRealExp (r • Y)) : ℂ)) 0 •
          ev x) := congrArg a (F.parameterEvaluation_realTangent d t Z Y x)
    _ = _ := by rw [h₁]; exact hact Y (ev x)

end ClassicalFPP.SectionFour
