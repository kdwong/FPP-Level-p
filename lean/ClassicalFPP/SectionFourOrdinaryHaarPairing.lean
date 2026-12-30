import ClassicalFPP.SectionFourSymplecticHaarPairing
import ClassicalFPP.SectionFourOrdinaryActualParabolicTangent
import ClassicalFPP.SectionFourOrdinaryActualCompactFactorization
import ClassicalFPP.SectionFourOrdinarySmoothCompactComparison
import ClassicalFPP.SectionFourOrdinaryRealTangentSum

/-! The compact Haar pairing for the prescribed ordinary central datum. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory Scheme WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ComplexConjugate ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.SectionFour

open scoped SymplecticHaar

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    («η» : Fin n → ℤ) (hη : Antitone «η») (hlen : 2 * s + j + b = n)
    (hform : ∀ i, «η» i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "K" => (pt ⟶ Grp.X KG)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos «η» hη hlen hform
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs «η»

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "P₀" => originalSymplecticCartanPair n
local notation "κ" => CompactRealPoints.pointHom (compactSymplecticCoordinateAlgebra n)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs

/-- The pairing of the opposite modules, its compact identification
and the positive reference form, expressed using a common evaluation. -/
def OrdinaryOppositeHaarForms
    {Λ A l : Type} [Neg Λ] [CommRing A] [HopfAlgebra ℂ A]
    [LieRing l] [LieAlgebra ℂ l] {L : GKCoordinates A l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData (P₀).pairCoordinates L)
    (χ : Λ → PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (ν : Λ) [MeasurableSpace K] («μ» : Measure K) (B₀ : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) : Prop :=
    let X (t : Λ) := (N.parameterFunctor (χ t) (P₀).preservesBracket).obj Z
    let ev (t : Λ) := N.parameterEvaluation (P₀).preservesBracket (χ t) Z
    let X_neg := X (-ν)
    let X_pos := X ν
    let π_neg := (pointRepresentation X_neg.coaction).comp κ
    let π_pos := (pointRepresentation X_pos.coaction).comp κ
    ∃ (B : X_neg.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ) (H : X_pos.V →ₗ⋆[ℂ] X_pos.V →ₗ[ℂ] ℂ)
      (E : Representation.Equiv π_pos π_neg),
      (∀ v w, B v w = ∫ k, B₀ (ev (-ν) (π_neg k v)) (ev ν (π_pos k w)) ∂ «μ») ∧
      B.SeparatingLeft ∧ (∀ k v w, B (π_neg k v) (π_pos k w) = B v w) ∧
      (∀ (Y : spR) v w,
        B (X_neg.action (1 ⊗ₜ[ℝ] Y) v) w + B v (X_pos.action (1 ⊗ₜ[ℝ] Y) w) = 0) ∧
      H.IsSymm ∧ (∀ v ≠ 0, 0 < (H v v).re) ∧
      (∀ k v w, H (π_pos k v) (π_pos k w) = H v w) ∧
      (∀ v, ev (-ν) (E v) = ev ν v) ∧ ∀ v w, B (E v) w = H v w

variable [MeasurableSpace (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]
  [BorelSpace (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]
  [MeasurableMul (specOver ℝ ℝ ⟶ (originalSymplecticCompactScheme n).X)]

section

variable {P EP Λ C : Type} [Group P] [TopologicalSpace P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [ChartedSpace EP P] [LieGroup 𝓘(ℝ, EP) ∞ P] [Neg Λ] [Group C]

local notation "XK" => Spec (CommRingCat.of (compactSymplecticCoordinateAlgebra n))
private local instance : Smooth (XK ↘ Base) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : TopologicalSpace (points ℝ XK ℝ) := realPointsTopology XK

local notation "𝔭₀" => GroupLieAlgebra 𝓘(ℝ, EP) P
local notation "M₀" => realSymplecticDefiningLieEquiv n
local notation "u₀" => LieGroups.homLieHom k₀ (realGroupHom_smooth (originalSymplecticCompactInclusion n))

private theorem compactSection_equiv_of_bijection
    {G₁ V₁ V₂ : Type} [Group G₁] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (π : Representation ℂ G₁ V₁)
    (i : C →* G₁) (σ : Representation ℂ C V₂) (ev : V₁ →ₗ[ℂ] V₂)
    (R S : Subrepresentation (coind i σ)) (hRS : R = S)
    (h : ∃ F : π.IntertwiningMap R.toRepresentation, Function.Bijective F ∧
      ∀ x k, (F x).val.val k = ev (π k x)) :
    ∃ e : Representation.Equiv π S.toRepresentation, ∀ x k, (e x).val.val k = ev (π k x) := by
  subst S
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F.ofBijective hF, h⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 449000 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Normalized evaluation supplies the differential identity for any inducing module. -/
private theorem haarForms_of_inducing_trace
    {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates A l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData (P₀).pairCoordinates L)
    (χ : Λ → PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (ν : Λ) («μ» : Measure K) [IsFiniteMeasure «μ»] [Measure.IsOpenPosMeasure «μ»]
    [Measure.IsMulLeftInvariant «μ»] [Measure.IsMulRightInvariant «μ»]
    (B₀ : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs₀ : B₀.IsSymm) (hp₀ : ∀ v ≠ 0, 0 < (B₀ v v).re)
    (p : P →* (pt ⟶ (SpG).X)) (hp : ContMDiff 𝓘(ℝ, EP) (Chart SpG) ∞ p)
    (hai : Function.Injective (LieGroups.homLieHom p hp))
    (hspan : (LieGroups.homLieHom p hp).toLinearMap.range ⊔ (u₀).toLinearMap.range = ⊤)
    (i : C →* K) (εM : C →* WithConv (A →ₐ[ℂ] ℂ))
    (X : 𝔭₀ → N.parabolicData.parabolic)
    (hX : ∀ Y, (X Y).val = (1 : ℂ) ⊗ₜ[ℝ] M₀ (LieGroups.homLieHom p hp Y))
    (htrace : ∀ Y : 𝔭₀,
      let D (t : Λ) (v : Z.V) := Z.action (N.parabolicData.projection (X Y)) v +
        (N.halfDensity.differential (X Y) + (χ t).differential (X Y)) • v
      ∀ v w, B₀ (D ν v) w + B₀ v (D (-ν) w) =
        (LinearMap.trace ℝ 𝔭₀ (LieAlgebra.ad ℝ 𝔭₀ Y) : ℂ) * B₀ v w)
    (hE : ∀ t,
      letI : ChartedSpace (Fin (realPointsDimension XK) → ℝ) K := by
        change ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ)
        exact realPointsChartedSpace XK
      (P₀).HasSmoothCompactPicture (K₀ := K) (C := C)
        (E := Fin (realPointsDimension XK) → ℝ) (H := Fin (realPointsDimension XK) → ℝ)
        L N (χ t) Z 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ) i κ εM) :
    OrdinaryOppositeHaarForms (n := n) N χ Z ν «μ» B₀ := by
  unfold OrdinaryOppositeHaarForms
  intro induced ev
  let σ := (pointRepresentation Z.coaction).comp εM
  let D (t : Λ) (Y : 𝔭₀) : Module.End ℂ Z.V :=
    Z.action (N.parabolicData.projection (X Y)) +
      (N.halfDensity.differential (X Y) + (χ t).differential (X Y)) • LinearMap.id
  refine symplectic_oppositeHaarPairing_of_evaluation (n := n) (EP := EP)
    p hp hai hspan i σ induced ev ν «μ» B₀ hs₀ hp₀ D htrace ?_ ?_
  · intro t Y v
    exact (congrArg (fun w ↦ ev t ((induced t).action w v)) (hX Y).symm).trans
      (N.parameterEvaluation_action (P₀).preservesBracket (χ t) Z (X Y) v)
  · intro t π W
    let W' : Subrepresentation (coind i σ) :=
      letI : ChartedSpace (Fin (realPointsDimension XK) → ℝ) K := by
        change ChartedSpace (Fin (realPointsDimension XK) → ℝ) (points ℝ XK ℝ)
        exact realPointsChartedSpace XK
      smoothLocallyFinitePart 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ) (coind i σ)
    have hW : W' = W := rfl
    exact compactSection_equiv_of_bijection π i σ (ev t) W' W hW (hE t)

end

private theorem haar_ad_trace {L N : Type} [LieRing L] [LieAlgebra ℝ L]
    [LieRing N] [LieAlgebra ℝ N] (e : L ≃ₗ⁅ℝ⁆ N) (x : L) :
    LinearMap.trace ℝ N (LieAlgebra.ad ℝ N (e x)) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x) := by
  rw [← LieAlgebra.conj_ad_apply e x, LinearMap.trace_conj']

set_option maxHeartbeats 395000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two ordinary modules at opposite real parameters carry the
normalized mixed pairing of compact Haar integration. The reference
form and this pairing agree under the compact parameter identification. -/
theorem centralOrdinary_exists_oppositeHaarPairing
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (centralOriginalInductionGeometry s hs hpos «η» hη hlen hform).SameCompactRestrictions J)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (F : SplitFlagSmoothScheme x.val) (Z : Representations.{0} J.leviPair)
    (ν : Module.Dual ℂ (G).splitSpace)
    («μ» : Measure K) [IsFiniteMeasure «μ»] [Measure.IsOpenPosMeasure «μ»]
    [Measure.IsMulLeftInvariant «μ»] [Measure.IsMulRightInvariant «μ»]
    (B₀ : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs₀ : B₀.IsSymm)
    (hp₀ : ∀ v ≠ 0, 0 < (B₀ v v).re)
    (htrace : ∀ (Y : J.outerRealParabolic),
      let N := J.data.outer
      let X : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
      let D (splitParameter : Module.Dual ℂ (G).splitSpace) (v : Z.V) :=
        Z.action (N.parabolicData.projection X) v +
          (N.halfDensity.differential X + (J.data.outerSplit.character splitParameter).differential X) • v
      ∀ v w, B₀ (D ν v) w + B₀ v (D (-ν) w) =
        (LinearMap.trace ℝ J.outerRealParabolic (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) * B₀ v w) :
    OrdinaryOppositeHaarForms (n := n) (Λ := Module.Dual ℂ (G).splitSpace)
      J.data.outer J.data.outerSplit.character Z ν «μ» B₀ := by
  let PG : Grp (Over Base) := F.parabolic
  letI : Smooth PG.X.hom := F.parabolic_smooth
  letI : IsAffine PG.X.left := by
    letI : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
    exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left
  let p₀ := F.originalRealParabolicInclusion hs
  let hp := F.originalRealParabolicInclusion_smooth hs
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  let a := LieGroups.homLieHom p₀ hp
  let u := LieGroups.homLieHom k₀ hk
  let M := realSymplecticDefiningLieEquiv n
  let iP := centralOrdinarySchemeRealLieEquiv hs hpos «η» hη hlen hform J x hx F
  have ha (Y : F.RealParabolicLie) : M (a Y) = (iP Y).val :=
    F.originalRealParabolicInclusion_differential hs hpos «η» hη hlen hform J hx Y
  have hu (Y : GroupLieAlgebra (Chart KG) K) : M (u Y) = originalCompactRealTangent n Y :=
    originalSymplecticCompactInclusion_differential n Y
  have hai : Function.Injective a := by
    intro Y Z h
    apply iP.injective
    exact Subtype.ext ((ha Y).symm.trans ((congrArg M h).trans (ha Z)))
  have hsum : Function.Surjective (a.toLinearMap.coprod u.toLinearMap) := by
    intro X
    have hsumX := centralOrdinaryParabolic_realTangent_sum hs hpos «η» hη hlen hform J (M X)
    refine hsumX.elim fun yz hYZ ↦ ?_
    let Y := yz.1
    let Z := yz.2
    refine ⟨(iP.symm Y, Z), M.injective ?_⟩
    change M (a (iP.symm Y) + u Z) = M X
    have ha' := (ha (iP.symm Y)).trans (congrArg Subtype.val (iP.apply_symm_apply Y))
    exact (map_add M _ _).trans ((congrArg₂ (fun a b : spR ↦ a + b) ha' (hu Z)).trans hYZ)
  have hspan : a.toLinearMap.range ⊔ u.toLinearMap.range = ⊤ := by
    rw [← LinearMap.range_coprod]
    exact LinearMap.range_eq_top.mpr hsum
  let X (Y : F.RealParabolicLie) : J.data.outer.parabolicData.parabolic :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] (iP Y).val, (iP Y).property⟩
  refine haarForms_of_inducing_trace (n := n) (EP := Fin (realPointsDimension PG.X.left) → ℝ)
    (Λ := Module.Dual ℂ (G).splitSpace) (L := J.leviPair) (C := WithConv (O₀ →ₐ[ℝ] ℝ))
    J.data.outer J.data.outerSplit.character Z ν «μ» B₀ hs₀ hp₀ p₀ hp hai hspan i₀ (complexPointHom O₀) X
    (fun Y ↦ congrArg (fun y : spR ↦ (1 : ℂ) ⊗ₜ[ℝ] y) (ha Y).symm) ?_ ?_
  · intro Y D v w
    have h := htrace (iP Y) v w
    exact h.trans (congrArg (fun t : ℝ ↦ (t : ℂ) * B₀ v w) (haar_ad_trace iP Y))
  · exact fun t ↦ centralOrdinary_exists_smoothCompactEquiv hs hpos «η» hη hlen hform J hJ Z t

end ClassicalFPP.SectionFour
