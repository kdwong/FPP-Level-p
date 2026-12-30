import ClassicalFPP.SectionFourOrdinaryActualCompactFactorization
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourOrdinarySchemeSmoothCharacter
import ClassicalFPP.SectionFourOrdinarySchemeModularTrace
import ClassicalFPP.SectionFourSplitFlagHaar

/-! The Haar normalization for the ordinary inducing datum with discrete planes. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

variable {n : ℕ} {c : Fin n → ℝ} (F : SplitFlagSmoothScheme c)
local notation "P" => (F.parabolic : Grp (Over Base))
local notation "Model" => (Fin (realPointsDimension (P).X.left) → ℝ)

private local instance ordinaryFlagAffine :
    IsAffine (P).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left

private local instance ordinaryFlagSmooth : Smooth (P).X.hom := F.parabolic_smooth

private local instance ordinaryFlagTopologicalGroup : IsTopologicalGroup (pt ⟶ (P).X) :=
  realPoints_isTopologicalGroup (G := (P).X.left)

private local instance ordinaryFlagLocallyCompact : LocallyCompactSpace (pt ⟶ (P).X) :=
  ChartedSpace.locallyCompactSpace (H := Model) (M := pt ⟶ (P).X)

private local instance ordinaryFlagSecondCountable : SecondCountableTopology (pt ⟶ (P).X) := by
  let f := F.parabolic.arrow ≫ bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
  let : TopologicalSpace (points ℝ (P).X.left ℝ) := realPointsTopology (P).X.left
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  let : IsClosedImmersion (bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)).hom.hom.left :=
    CommHopfAlgCat.isClosedImmersion_quotientSpecι
      (GeneralLinear.coordinateHopfAlgebra ℝ (n + n)) (bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n))
  let : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  let : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin (n + n)) ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix (Fin (n + n)) (Fin (n + n)) ℝ)).isEmbedding.secondCountableTopology
  exact (isClosedEmbedding_generalLinearRealPointHom (P).X.left (n + n) f).isEmbedding.secondCountableTopology

private theorem ordinaryFlagHaarHalfModular_hasDerivAt (X : F.RealParabolicLie) :
    HasDerivAt (fun t : ℝ ↦ (halfModularCharacter (F.parabolicRealExp (t • X)) : ℂ))
      (((LinearMap.trace ℝ F.RealParabolicLie (LieAlgebra.ad ℝ F.RealParabolicLie X)) / 2 : ℝ) : ℂ) 0 := by
  have h := F.normalization_hasDerivAt (fun _ : Unit ↦ (0 : ℝ)) (fun _ : Unit ↦ (0 : ℂ)) X
  dsimp only at h
  have hzero (p : pt ⟶ (P).X) : (F.parameterCharacter (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ 0) p : ℂ) = 1 := by
    change (splitFlagParameterCharacter c (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ 0) (F.parabolicRealEquiv p) : ℂ) = 1
    simp only [splitFlagParameterCharacter_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero]
  simp only [hzero, mul_one, lemma47SplitDeterminantParameters_differential, zero_mul,
    Finset.sum_const_zero, add_zero, lemma47SplitRealParabolicTangent_halfDensity] at h
  rw [← LieAlgebra.conj_ad_apply F.parabolicRealLieEquiv, LinearMap.trace_conj'] at h
  exact h

variable {s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- The scalar character used in normalized smooth induction for the
chosen ordinary flag is the Haar half-density times the determinant parameter. -/
def centralOrdinarySchemeNormalizedCharacter (x : centralSplitFunctions s hs)
    (S : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) :
    (pt ⟶ (S.parabolic : Grp (Over Base)).X) →* ℂˣ :=
  (halfModularCharacter : (pt ⟶ (S.parabolic : Grp (Over Base)).X) →* ℂˣ) *
    centralOrdinarySchemeParameterCharacter hs hpos mu hmu hlen hform x S ν

/-- Both factors of the normalizing character are trivial at a point
of the actual compact intersection. -/
theorem centralOrdinarySchemeNormalizedCharacter_eq_one_at_compact
    (x : centralSplitFunctions s hs) (S : SplitFlagSmoothScheme x.val)
    (ν : Module.Dual ℂ (G).splitSpace)
    (p : pt ⟶ (S.parabolic : Grp (Over Base)).X)
    (k : pt ⟶ (originalSymplecticCompactScheme n).X)
    (hpk : S.originalRealParabolicInclusion hs p =
      realGroupHom (originalSymplecticCompactInclusion n) k) :
    centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x S ν p = 1 := by
  let K := originalSymplecticCompactScheme n
  let XK := Spec (CommRingCat.of (compactSymplecticCoordinateAlgebra n))
  let Kᵣ := pt ⟶ K.X
  letI : Smooth K.X.hom := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
    exact (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
  letI : CompactSpace Kᵣ := by
    change @CompactSpace (points ℝ XK ℝ) (realPointsTopology XK)
    exact compactSpace_originalCompactRealPoints n
  letI : Smooth (symplecticGroupScheme ℝ n).X.hom := symplecticGroupScheme_smooth ℝ n
  let k₀ := realGroupHom (originalSymplecticCompactInclusion n)
  let p₀ := S.originalRealParabolicInclusion hs
  let C := k₀.range.comap p₀
  have hK : IsCompact (k₀.range : Set (pt ⟶ (symplecticGroupScheme ℝ n).X)) := by
    change IsCompact (Set.range k₀)
    exact isCompact_range (realGroupHom_smooth (originalSymplecticCompactInclusion n)).continuous
  letI : CompactSpace C :=
    isCompact_iff_compactSpace.mp ((S.originalRealParabolicInclusion_isClosedEmbedding hs).isCompact_preimage hK)
  have hp : p ∈ C := ⟨k, hpk.symm⟩
  have hδ : (halfModularCharacter p : ℂˣ) = 1 :=
    halfModularCharacter_eq_one_of_compact C.subtype continuous_subtype_val ⟨p, hp⟩
  have ho := originalSymplecticCompactInclusion_orthogonal n k
  rw [← hpk, S.originalRealParabolicInclusion_matrix hs] at ho
  have hν : centralOrdinarySchemeParameterCharacter hs hpos mu hmu hlen hform x S ν p = 1 :=
    centralOrdinaryFlagParameterCharacter_eq_one_of_orthogonal hs hpos mu hmu hlen hform x ν
      (S.originalParabolicRealEquiv hs p) ho
  rw [centralOrdinarySchemeNormalizedCharacter, MonoidHom.mul_apply, hδ, hν, mul_one]

/-- The actual Haar half-density and determinant parameter have together
the prescribed scalar differential of ordinary induction. -/
theorem centralOrdinarySchemeNormalizedCharacter_hasDerivAt
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (S : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) (X : S.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx S X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    HasDerivAt (fun t : ℝ ↦ (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x S ν
      (S.parabolicRealExp (t • X)) : ℂ))
      (J.data.outer.halfDensity.differential Z + (J.data.outerSplit.character ν).differential Z) 0 := by
  intro Y Z
  have hr := centralOrdinarySchemeRadicalTrace hs hpos mu hmu hlen hform J x hx S X
  change _ = (LinearMap.trace ℝ S.RealParabolicLie (LieAlgebra.ad ℝ S.RealParabolicLie X) : ℂ) at hr
  have hhalf : J.data.outer.halfDensity.differential Z =
      (((LinearMap.trace ℝ S.RealParabolicLie (LieAlgebra.ad ℝ S.RealParabolicLie X)) / 2 : ℝ) : ℂ) := by
    rw [J.data.outer.halfTrace, hr]
    push_cast
    ring
  have hH := (ordinaryFlagHaarHalfModular_hasDerivAt S X).congr_deriv hhalf.symm
  have hχ := centralOrdinarySchemeParameterCharacter_hasDerivAt hs hpos mu hmu hlen hform J x hx S ν X
  simpa only [centralOrdinarySchemeNormalizedCharacter, MonoidHom.mul_apply, Units.val_mul,
    zero_smul, S.parabolicRealExp_zero, map_one, Units.val_one, one_mul, mul_one] using hH.fun_mul hχ

/-- The actual normalizing character is smooth on the real parabolic. -/
theorem centralOrdinarySchemeNormalizedCharacter_smooth (x : centralSplitFunctions s hs)
    (S : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) :
    ContMDiff (Chart (S.parabolic : Grp (Over Base))) 𝓘(ℝ, ℂ) ∞
      (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x S ν) :=
  (contMDiff_halfModularCharacter (I := Chart (S.parabolic : Grp (Over Base)))).mul
    (centralOrdinarySchemeParameterCharacter_smooth hs hpos mu hmu hlen hform x S ν)

/-- The Lie differential of the smooth normalizing character is the sum
of the algebraic half-density and split-parameter differentials. -/
theorem centralOrdinarySchemeNormalizedCharacter_differential
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (S : SplitFlagSmoothScheme x.val) (ν : Module.Dual ℂ (G).splitSpace) (X : S.RealParabolicLie) :
    let Y := centralOrdinarySchemeRealLieEquiv hs hpos mu hmu hlen hform J x hx S X
    let Z : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    scalarCharacterLieDifferential
      (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform x S ν)
      (centralOrdinarySchemeNormalizedCharacter_smooth hs hpos mu hmu hlen hform x S ν) X =
      J.data.outer.halfDensity.differential Z + (J.data.outerSplit.character ν).differential Z :=
  (ClassicalFPP.NormalizedParabolic.scalarCharacter_exp_hasDerivAt _
    (centralOrdinarySchemeNormalizedCharacter_smooth hs hpos mu hmu hlen hform x S ν) X).unique
    (centralOrdinarySchemeNormalizedCharacter_hasDerivAt hs hpos mu hmu hlen hform J x hx S ν X)

end ClassicalFPP.SectionFour
