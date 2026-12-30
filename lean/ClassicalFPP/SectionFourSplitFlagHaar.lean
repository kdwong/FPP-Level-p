import ClassicalFPP.ModularCharacterEquiv
import ClassicalFPP.SectionFourSplitFlagLeviCoinduction
import Mathlib.Tactic.Group
import Mathlib.Topology.Instances.Matrix
import ClassicalFPP.SectionFourOriginalCompactSchemeInclusion
import ClassicalFPP.SectionFourOriginalCompactRationality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexOneParameterCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
import ClassicalFPP.SectionFourTrivialDeterminantComparison
import ClassicalFPP.ParabolicParameterCharacters
import ClassicalFPP.SectionFourSplitFlagLeviModular
import ClassicalFPP.SectionFourSplitFlagRadicalTangent
import ClassicalFPP.SectionFourSplitFlagSchemeTangent
import ClassicalFPP.SectionFourTrivialModularTrace
import ClassicalFPP.SectionFourSplitFlagSmoothScheme
import ClassicalFPP.RealMatrixLogDet
import ClassicalFPP.RetainedImaginaryParameterSpecialization

/-! The modular character on the Levi section of the smooth symplectic flag parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Matrix Topology TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

private local instance flagModularTopologicalGroup (Q : Grp (Over Base)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

private local instance flagModularLocallyCompact (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : LocallyCompactSpace (pt ⟶ Q.X) :=
  ChartedSpace.locallyCompactSpace (H := Model Q) (M := pt ⟶ Q.X)

private theorem flagModularSecondCountable {Q : Grp (Over Base)} {d : ℕ}
    (f : Q ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion f.hom.hom.left] :
    SecondCountableTopology (pt ⟶ Q.X) := by
  let : TopologicalSpace (points ℝ Q.X.left ℝ) := realPointsTopology Q.X.left
  let : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix (Fin d) (Fin d) ℝ)).isEmbedding.secondCountableTopology
  exact (isClosedEmbedding_generalLinearRealPointHom Q.X.left d f).isEmbedding.secondCountableTopology

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "P" => (S.parabolic : Grp (Over Base))
local notation "Levi" => (S.levi : Grp (Over Base))
local notation "N" => equalizerSubobject (S.retraction ≫ S.sectionHom) (0 : P ⟶ P)
local notation "U" => (N : Grp (Over Base))
local notation "ρ" => bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)

private local instance flagModularAmbientSmooth (n : ℕ) : Smooth (symplecticGroupScheme ℝ n).X.hom :=
  symplecticGroupScheme_smooth ℝ n

private local instance flagModularParabolicClosed : IsClosedImmersion S.parabolic.arrow.hom.hom.left :=
  S.parabolic_closed

private local instance flagModularLeviClosed : IsClosedImmersion S.levi.arrow.hom.hom.left :=
  S.levi_closed

private local instance flagModularRadicalClosed : IsClosedImmersion (N).arrow.hom.hom.left :=
  S.radical_unipotent.choose.1

private local instance flagModularParabolicAffine : IsAffine (P).X.left :=
  isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

private local instance flagModularLeviAffine : IsAffine (Levi).X.left :=
  isAffine_of_isAffineHom S.levi.arrow.hom.hom.left

private local instance flagModularRadicalAffine : IsAffine (U).X.left :=
  isAffine_of_isAffineHom (N).arrow.hom.hom.left

private local instance flagModularParabolicSmooth : Smooth (P).X.hom := S.parabolic_smooth
private local instance flagModularLeviSmooth : Smooth (Levi).X.hom := S.levi_smooth
private local instance flagModularRadicalSmooth : Smooth (U).X.hom := S.radical_unipotent.choose.2.1

private local instance flagModularDefiningClosed : IsClosedImmersion (ρ).hom.hom.left :=
  CommHopfAlgCat.isClosedImmersion_quotientSpecι
    (GeneralLinear.coordinateHopfAlgebra ℝ (n + n)) (bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n))

/-- On the Levi section, the actual Haar modular character is the Levi
modular character times the absolute determinant of the infinitesimal
conjugation on the unipotent radical. The latter differential intertwines
with adjoint action in the original symplectic group. -/
theorem SplitFlagSmoothScheme.exists_levi_modular_eq_det_mul (l : pt ⟶ (Levi).X) :
    let D := LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG)
      (realGroupHom ((N).arrow ≫ S.parabolic.arrow))
    ∃ a : (pt ⟶ (U).X) ≃ₜ* (pt ⟶ (U).X),
      (∀ x, realGroupHom (N).arrow (a x) = MulAut.conj (realGroupHom S.sectionHom l)
        (realGroupHom (N).arrow x)) ∧
      (∀ v : Tangent U, D (LieGroups.homLieDifferential (I := Chart U) (J := Chart U)
        a.toMulEquiv.toMonoidHom v) =
        LieGroups.lieAdjoint (I := Chart SpG) (realGroupHom S.levi.arrow l) (D v)) ∧
      (Measure.modularCharacter (realGroupHom S.sectionHom l) : ℝ) =
        |(LieGroups.homLieDifferential (I := Chart U) (J := Chart U)
          a.toMulEquiv.toMonoidHom).det| * (Measure.modularCharacter l : ℝ) := by
  intro D
  let i := realGroupHom (N).arrow
  let j := realGroupHom S.sectionHom
  let ⟨E, hE, _⟩ := exists_specializationKernel_realPointsHomeomorph
    (S.retraction ≫ S.sectionHom) S.sectionHom S.retraction rfl S.section_retract
  let a (z : pt ⟶ (Levi).X) :=
    Classical.choose (exists_smooth_conjugation_realPoints_of_normal N S.radical_normal S.parabolic.arrow (j z))
  have ha (z : pt ⟶ (Levi).X) :=
    Classical.choose_spec (exists_smooth_conjugation_realPoints_of_normal
      N S.radical_normal S.parabolic.arrow (j z))
  have hcomm (z : pt ⟶ (Levi).X) (x : pt ⟶ (U).X) : j z * i x = i (a z x) * j z := by
    rw [(ha z).2.2.1 x, MulAut.conj_apply, inv_mul_cancel_right]
  have hz : realGroupHom S.parabolic.arrow (j l) = realGroupHom S.levi.arrow l := by
    change (l ≫ S.sectionHom.hom.hom) ≫ S.parabolic.arrow.hom.hom = l ≫ S.levi.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, S.section_over]
  refine ⟨a l, (ha l).2.2.1, fun v ↦ ?_, ?_⟩
  · rw [← hz]
    exact (ha l).2.2.2 v
  · let f := ((N).arrow ≫ S.parabolic.arrow) ≫ (ρ)
    let g := S.levi.arrow ≫ (ρ)
    let : IsClosedImmersion f.hom.hom.left := by
      dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
      infer_instance
    let : IsClosedImmersion g.hom.hom.left := by
      dsimp only [g, Grp.comp_hom_hom, Over.comp_left]
      infer_instance
    let : SecondCountableTopology (pt ⟶ (U).X) := flagModularSecondCountable f
    let : SecondCountableTopology (pt ⟶ (Levi).X) := flagModularSecondCountable g
    borelize (pt ⟶ (P).X) (pt ⟶ (Levi).X) (pt ⟶ (U).X)
    have hm := modularCharacter_eq_haarChar_mul_of_split i j E hE a hcomm l
    have hdet := unipotent_mulEquivHaarChar_eq_abs_det S.radical_unipotent.choose_spec f
      (volume : Measure (Model U)) (a l) (ha l).1 (ha l).2.1
    have hreal := congrArg ENNReal.toReal hdet
    simp only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
    exact (congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) hm).trans
      (by rw [NNReal.coe_mul, hreal])


/-- Along a Levi exponential, the derivative of the quotient of the
parabolic and Levi modular characters is the trace of the bracket
operator on the radical tangent. -/
theorem SplitFlagSmoothScheme.exists_hasDerivAt_relativeModular (Y : Tangent Levi) :
    let D := LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG)
      (realGroupHom ((N).arrow ≫ S.parabolic.arrow))
    let Z := LieGroups.homLieDifferential (I := Chart Levi) (J := Chart SpG)
      (realGroupHom S.levi.arrow) Y
    let l (t : ℝ) := lieGroupExp (I := Chart Levi) (t • Y)
    ∃ A : Module.End ℝ (Tangent U),
      (∀ v, D (A v) = ⁅Z, D v⁆) ∧
      HasDerivAt (fun t : ℝ ↦ (Measure.modularCharacter (realGroupHom S.sectionHom (l t)) : ℝ) /
        (Measure.modularCharacter (l t) : ℝ)) (LinearMap.trace ℝ (Tangent U) A) 0 := by
  intro D Z l
  let Uinc := (N).arrow ≫ S.parabolic.arrow
  have hi : Function.Injective (realGroupHom Uinc) :=
    (subgroupSchemePoints_injective SpG S.parabolic pt).comp (subgroupSchemePoints_injective P N pt)
  let : Finite (realGroupHom Uinc).ker := by
    rw [(realGroupHom Uinc).ker_eq_bot_iff.mpr hi]
    infer_instance
  have hD : Function.Injective D :=
    injective_mfderiv_of_finite_ker (realGroupHom Uinc) (realGroupHom_smooth Uinc)
  obtain ⟨K, hK⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD)
  have hKD (v : Tangent U) : K (D v) = v := LinearMap.congr_fun hK v
  let A : Module.End ℝ (Tangent U) := K.comp ((LieAlgebra.ad ℝ (Tangent SpG) Z).comp D.toLinearMap)
  choose a _ hAd hm using fun t : ℝ ↦ S.exists_levi_modular_eq_det_mul (l t)
  let T (t : ℝ) := LieGroups.homLieDifferential (I := Chart U) (J := Chart U) (a t).toMulEquiv.toMonoidHom
  have hExp (t : ℝ) : realGroupHom S.levi.arrow (l t) = lieGroupExp (I := Chart SpG) (t • Z) := by
    change realGroupHom S.levi.arrow (lieGroupExp (I := Chart Levi) (t • Y)) = _
    rw [lieGroupExp_naturality (realGroupHom S.levi.arrow) (realGroupHom_smooth S.levi.arrow), map_smul]
    rfl
  have hAd' (t : ℝ) (v : Tangent U) :
      D (T t v) = LieGroups.lieAdjoint (I := Chart SpG) (lieGroupExp (I := Chart SpG) (t • Z)) (D v) := by
    rw [← hExp]
    exact hAd t v
  let M := Matrix (Fin (n + n)) (Fin (n + n)) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let : TopologicalSpace (points ℝ (SpG).X.left ℝ) := realPointsTopology (SpG).X.left
  let f : (pt ⟶ (SpG).X) →* Mˣ := generalLinearRealPointHom (SpG).X.left (n + n) (ρ)
  have hf : ContMDiff (Chart SpG) 𝓘(ℝ, M) ∞ f :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom f
      (continuous_generalLinearRealPointHom (SpG).X.left (n + n) (ρ))
  let : Finite f.ker := by
    rw [f.ker_eq_bot_iff.mpr (injective_generalLinearRealPointHom (SpG).X.left (n + n) (ρ))]
    infer_instance
  have hvar (v : Tangent U) :
      HasDerivAt (fun t : ℝ ↦
        (LieGroups.lieAdjoint (I := Chart SpG) (lieGroupExp (I := Chart SpG) (t • Z)) (D v) : Model SpG))
        (⁅Z, D v⁆ : Tangent SpG) 0 :=
    (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential f hf
      (injective_mfderiv_of_finite_ker f hf)).2 Z (D v)
  have hT (v : Tangent U) : HasDerivAt (fun t : ℝ ↦ (T t v : Model U)) (A v) 0 := by
    let K₀ : Model SpG →ₗ[ℝ] Model U := K
    have h := K₀.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hvar v)
    change HasDerivAt (fun t : ℝ ↦
      (K (LieGroups.lieAdjoint (I := Chart SpG) (lieGroupExp (I := Chart SpG) (t • Z)) (D v)) : Model U))
      (A v) 0 at h
    simpa only [← hAd', hKD] using h
  have hA (v : Tangent U) : D (A v) = ⁅Z, D v⁆ := by
    let D₀ : Model U →L[ℝ] Model SpG := D
    have h := D₀.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hT v)
    change HasDerivAt (fun t : ℝ ↦ (D (T t v) : Model SpG)) (D (A v)) 0 at h
    simp only [hAd'] at h
    change (D (A v) : Model SpG) = ((⁅Z, D v⁆ : Tangent SpG) : Model SpG)
    funext i
    let e : Model SpG →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h₁ := e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have h₂ := e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hvar v)
    exact h₁.unique h₂
  refine ⟨A, hA, ?_⟩
  let J := Fin (realPointsDimension (U).X.left)
  let b : Module.Basis J ℝ (Tangent U) := Pi.basisFun ℝ J
  let C (t : ℝ) := (T t).toLinearMap.toMatrix b b
  have hC0 : C 0 = 1 := by
    have hT0 : (T 0).toLinearMap = LinearMap.id := by
      ext v
      apply hD
      change D (T 0 v) = D v
      simpa only [zero_smul, lieGroupExp_zero, LieGroups.lieAdjoint_one,
        ContinuousLinearMap.id_apply] using hAd' 0 v
    simp [C, hT0]
  have hC : HasDerivAt C (A.toMatrix b b) 0 := by
    let ofRows : (J → J → ℝ) →L[ℝ] Matrix J J ℝ := LinearMap.id.toContinuousLinearMap
    have hp : HasDerivAt (fun t i j ↦ C t i j) (fun i j ↦ (A.toMatrix b b) i j) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      let e : Model U →ₗ[ℝ] ℝ := b.coord i
      have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hT (b j))
      change HasDerivAt (fun t : ℝ ↦ b.coord i (T t (b j))) (b.coord i (A (b j))) 0 at h
      change HasDerivAt (fun t : ℝ ↦ C t i j) ((A.toMatrix b b) i j) 0
      simp only [C, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
      exact h
    exact ofRows.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hDet : HasDerivAt (fun t ↦ (C t).det) (LinearMap.trace ℝ (Tangent U) A) 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    have h := ClassicalFPP.MatrixNormalization.hasFDerivAt_det_one (𝕜 := ℝ) (n := J)
    rw [← hC0] at h
    exact h.comp_hasDerivAt (0 : ℝ) hC
  have hAbs : HasDerivAt (fun t ↦ |(C t).det|) (LinearMap.trace ℝ (Tangent U) A) 0 := by
    have hp : 0 < (C 0).det := by simp [hC0]
    simpa only [Function.comp_def, one_mul] using (hasDerivAt_abs_pos hp).comp (0 : ℝ) hDet
  have hEq (t : ℝ) : (Measure.modularCharacter (realGroupHom S.sectionHom (l t)) : ℝ) /
      (Measure.modularCharacter (l t) : ℝ) = |(C t).det| := by
    have hn : (Measure.modularCharacter (l t) : ℝ) ≠ 0 := by
      intro h
      have he := congrArg (fun x : ℝ≥0 ↦ (x : ℝ))
        ((Measure.modularCharacter (G := pt ⟶ (Levi).X)).map_mul (l t) (l t)⁻¹)
      simp only [mul_inv_cancel, map_one, NNReal.coe_one, NNReal.coe_mul, h, zero_mul, one_ne_zero] at he
    rw [hm t, mul_div_cancel_right₀ _ hn]
    change |(T t).det| = |((T t).toLinearMap.toMatrix b b).det|
    rw [LinearMap.det_toMatrix]
  exact hAbs.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)


set_option maxHeartbeats 3000000 in
/-- The relative modular derivative on a Levi exponential is the adjoint
trace on the signed matrix parabolic. -/
theorem SplitFlagSmoothScheme.hasDerivAt_relativeModular_trace (Y : Tangent Levi) :
    let X := S.parabolicRealLieEquiv
      (LieGroups.homLieDifferential (I := Chart Levi) (J := Chart P) (realGroupHom S.sectionHom) Y)
    let l (t : ℝ) := lieGroupExp (I := Chart Levi) (t • Y)
    HasDerivAt (fun t : ℝ ↦ (Measure.modularCharacter (realGroupHom S.sectionHom (l t)) : ℝ) /
      (Measure.modularCharacter (l t) : ℝ))
        (LinearMap.trace ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c)
          (LieAlgebra.ad ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c) X)) 0 := by
  intro X l
  obtain ⟨A, hA, hd⟩ := S.exists_hasDerivAt_relativeModular Y
  let e := S.radicalRealLieEquiv
  let Z := LieGroups.homLieDifferential (I := Chart Levi) (J := Chart SpG)
    (realGroupHom S.levi.arrow) Y
  let F := realSymplecticDefiningLieEquiv n
  let D := LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG)
    (realGroupHom ((N).arrow ≫ S.parabolic.arrow))
  have hv (v : Tangent U) : (e v).val.val = F (D v) := S.radicalRealLieEquiv_apply v
  have hcomp : (realGroupHom S.parabolic.arrow).comp (realGroupHom S.sectionHom) =
      realGroupHom S.levi.arrow := by
    apply MonoidHom.ext
    intro z
    change (z ≫ S.sectionHom.hom.hom) ≫ S.parabolic.arrow.hom.hom = z ≫ S.levi.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, S.section_over]
  have hZX : X.val = F Z := by
    have h := LieGroups.homLieDifferential_comp (I := Chart Levi) (J := Chart P) (L := Chart SpG)
      (realGroupHom S.sectionHom) (realGroupHom S.parabolic.arrow)
      (realGroupHom_smooth S.sectionHom) (realGroupHom_smooth S.parabolic.arrow)
    rw [hcomp] at h
    exact (congrArg (fun R : Model Levi →L[ℝ] Model SpG ↦ F (R Y)) h).symm
  have he : e.toLinearEquiv.conj A = lemma47SplitRadicalAdjoint c X := by
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := e.surjective y
    apply Subtype.ext
    apply Subtype.ext
    change (e (A (e.symm (e v)))).val.val = ⁅X.val, (e v).val.val⁆
    calc
      _ = (e (A v)).val.val :=
        congrArg (fun u : Tangent U ↦ (e (A u)).val.val) (e.symm_apply_apply v)
      _ = F (D (A v)) := hv _
      _ = F ⁅Z, D v⁆ := congrArg F (hA v)
      _ = ⁅F Z, F (D v)⁆ := F.map_lie Z (D v)
      _ = _ := congrArg₂ (fun a b ↦ ⁅a, b⁆) hZX.symm (hv v).symm
  apply hd.congr_deriv
  rw [lemma47SplitReal_trace_ad_eq_radical, ← LinearMap.trace_conj' A e.toLinearEquiv, he]


/-- The derivative of the actual Haar half-modular character along a Levi
exponential equals one half of the signed matrix parabolic adjoint trace. -/
theorem SplitFlagSmoothScheme.hasDerivAt_halfModular_leviExp (Y : Tangent Levi) :
    let Z := LieGroups.homLieDifferential (I := Chart Levi) (J := Chart P)
      (realGroupHom S.sectionHom) Y
    let X := S.parabolicRealLieEquiv Z
    HasDerivAt (fun t : ℝ ↦
      (halfModularCharacter (lieGroupExp (I := Chart P) (t • Z)) : ℂ))
        (((LinearMap.trace ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c)
          (LieAlgebra.ad ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c) X)) / 2 : ℝ) : ℂ) 0 := by
  intro Z X
  let j := realGroupHom S.sectionHom
  let l (t : ℝ) := lieGroupExp (I := Chart Levi) (t • Y)
  let m (t : ℝ) := (Measure.modularCharacter (j (l t)) : ℝ)
  let b := LinearMap.trace ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (LieAlgebra.ad ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c) X)
  have hm : HasDerivAt m b 0 := by
    simpa only [S.levi_modularCharacter_eq_one, NNReal.coe_one, div_one] using
      S.hasDerivAt_relativeModular_trace Y
  have hm0 : m 0 = 1 := by simp [m, l, j, lieGroupExp_zero]
  have hj (t : ℝ) : j (l t) = lieGroupExp (I := Chart P) (t • Z) := by
    change j (lieGroupExp (I := Chart Levi) (t • Y)) = _
    rw [lieGroupExp_naturality j (realGroupHom_smooth S.sectionHom), map_smul]
    rfl
  have hs := (Real.hasDerivAt_sqrt (show m 0 ≠ 0 by rw [hm0]; exact one_ne_zero)).comp (0 : ℝ) hm
  have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  have hh' : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (m t) : ℂ)) ((b / 2 : ℝ) : ℂ) 0 := by
    simpa only [Function.comp_def, hm0, Real.sqrt_one, mul_one, one_div, ← div_eq_inv_mul,
      Complex.ofRealCLM_apply] using hh
  apply hh'.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change (halfModularCharacter (lieGroupExp (I := Chart P) (t • Z)) : ℂ) =
    (Real.sqrt (m t) : ℂ)
  rw [halfModularCharacter_coe, ← hj]


private local instance flagModularParabolicSecondCountable :
    SecondCountableTopology (pt ⟶ (P).X) := by
  let f := S.parabolic.arrow ≫ (ρ)
  let : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  exact flagModularSecondCountable f

private theorem flagModular_realGroupHom_comp {A B C : Grp (Over Base)}
    (f : A ⟶ B) (g : B ⟶ C) : realGroupHom (f ≫ g) = (realGroupHom g).comp (realGroupHom f) := by
  apply MonoidHom.ext
  intro z
  change z ≫ (f ≫ g).hom.hom = (z ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

attribute [local instance] LieRing.ofAssociativeRing

set_option maxHeartbeats 3000000 in
/-- The infinitesimal Haar half-modular character on the full real
parabolic is one half of the signed matrix adjoint trace. -/
theorem SplitFlagSmoothScheme.halfModular_differential_signed (Z : Tangent P) :
    scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ)
      (contMDiff_halfModularCharacter (I := Chart P)) Z =
      (((LinearMap.trace ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c)
          (LieAlgebra.ad ℝ (lemma47SplitParabolicMatrixLie (S := ℝ) c)
            (S.parabolicRealLieEquiv Z))) / 2 : ℝ) : ℂ) := by
  let d := scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ)
    (contMDiff_halfModularCharacter (I := Chart P))
  let E := S.parabolicRealLieEquiv
  let p := lemma47SplitParabolicMatrixLie (S := ℝ) c
  let T : Tangent P →ₗ[ℝ] ℂ :=
    (1 / 2 : ℝ) • (Complex.ofRealCLM.toLinearMap.comp
      ((LinearMap.trace ℝ p).comp ((LieAlgebra.ad ℝ p).toLinearMap.comp E.toLinearEquiv.toLinearMap)))
  have hT (Y : Tangent P) : T Y = (((LinearMap.trace ℝ p (LieAlgebra.ad ℝ p (E Y))) / 2 : ℝ) : ℂ) := by
    change (1 / 2 : ℝ) • ((LinearMap.trace ℝ p (LieAlgebra.ad ℝ p (E Y)) : ℝ) : ℂ) = _
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  let ds := LieGroups.homLieDifferential (I := Chart Levi) (J := Chart P) (realGroupHom S.sectionHom)
  let du := LieGroups.homLieDifferential (I := Chart U) (J := Chart P) (realGroupHom (N).arrow)
  have hlev (Y : Tangent Levi) : d (ds Y) = T (ds Y) := by
    rw [hT]
    exact (ClassicalFPP.NormalizedParabolic.scalarCharacter_exp_hasDerivAt
      (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ) (contMDiff_halfModularCharacter (I := Chart P))
      (ds Y)).unique (S.hasDerivAt_halfModular_leviExp Y)
  have hcompU (v : Tangent U) : E (du v) = (S.radicalRealLieEquiv v).val := by
    apply Subtype.ext
    rw [S.parabolicRealLieEquiv_apply, S.radicalRealLieEquiv_apply]
    have h := LieGroups.homLieDifferential_comp (I := Chart U) (J := Chart P) (L := Chart SpG)
      (realGroupHom (N).arrow) (realGroupHom S.parabolic.arrow)
      (realGroupHom_smooth (N).arrow) (realGroupHom_smooth S.parabolic.arrow)
    rw [← flagModular_realGroupHom_comp] at h
    exact (congrArg (fun R : Model U →L[ℝ] Model SpG ↦ realSymplecticDefiningLieEquiv n (R v)) h).symm
  obtain ⟨H, hH⟩ := lemma47SplitRadical_exists_surjective_ad c
  have hrad (v : Tangent U) : d (du v) = T (du v) := by
    obtain ⟨a, ha⟩ := hH (S.radicalRealLieEquiv v)
    have hb : ⁅H, a.val⁆ = E (du v) := (congrArg Subtype.val ha).trans (hcompU v).symm
    have hy : ⁅E.symm H, E.symm a.val⁆ = du v := by
      apply E.injective
      change E ⁅E.symm H, E.symm a.val⁆ = E (du v)
      rw [E.map_lie, E.apply_symm_apply, E.apply_symm_apply, hb]
    have hd : d (du v) = 0 := by
      rw [← hy, d.map_lie, Ring.lie_def, mul_comm, sub_self]
    have ht : LinearMap.trace ℝ p (LieAlgebra.ad ℝ p (E (du v))) = 0 := by
      rw [← hb, (LieAlgebra.ad ℝ p).map_lie, LinearMap.trace_lie]
    rw [hd, hT, ht, zero_div, Complex.ofReal_zero]
  have hid : realGroupHom (𝟙 P) = MonoidHom.id (pt ⟶ (P).X) := by
    apply MonoidHom.ext
    intro x
    change x ≫ 𝟙 (P).X = x
    exact Category.comp_id _
  have hsum := specialization_realDifferential_range_eq_sup (𝟙 P)
    S.retraction S.sectionHom S.section_retract (N) rfl
  simp only [Category.comp_id, hid, LieGroups.homLieDifferential_id] at hsum
  have hmem : Z ∈ du.toLinearMap.range ⊔ ds.toLinearMap.range := by
    rw [← hsum]
    exact ⟨Z, rfl⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨y, rfl⟩, hz⟩ := Submodule.mem_sup.mp hmem
  change d Z = _
  rw [← hT Z, ← hz, map_add, map_add]
  exact congrArg₂ (· + ·) (hrad v) (hlev y)

/-- The smooth Haar half-modular differential equals the half-density
in the algebraic inducing data of the split flag. -/
theorem SplitFlagSmoothScheme.halfModular_differential_algebraic (Z : Tangent P) :
    scalarCharacterLieDifferential (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ)
      (contMDiff_halfModularCharacter (I := Chart P)) Z =
        (lemma47SplitNormalizedData c).halfDensity.differential
          (lemma47SplitRealParabolicTangent c (S.parabolicRealLieEquiv Z)) :=
  (S.halfModular_differential_signed Z).trans
    (lemma47SplitRealParabolicTangent_halfDensity c (S.parabolicRealLieEquiv Z)).symm


/-- The determinant parameter on the original real points of the smooth
split flag parabolic. -/
def SplitFlagSmoothScheme.parameterCharacter {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) : (pt ⟶ (P).X) →* ℂˣ :=
  (splitFlagParameterCharacter c a ν).comp S.parabolicRealEquiv.toMonoidHom

/-- The determinant parameter has the prescribed algebraic differential
along every original parabolic exponential. -/
theorem SplitFlagSmoothScheme.parameterCharacter_hasDerivAt {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) (Z : Tangent P) :
    HasDerivAt (fun t : ℝ ↦ (S.parameterCharacter a ν (S.parabolicRealExp (t • Z)) : ℂ))
      ((lemma47SplitDeterminantParameters c a ν).differential
        (lemma47SplitRealParabolicTangent c (S.parabolicRealLieEquiv Z))) 0 := by
  let curve (t : ℝ) : symplecticSplitFlagParabolic c := S.parabolicRealEquiv (S.parabolicRealExp (t • Z))
  have hzero : curve 0 = 1 := by
    change S.parabolicRealEquiv (S.parabolicRealExp (0 • Z)) = 1
    rw [zero_smul, S.parabolicRealExp_zero, map_one]
  let Y := S.parabolicRealLieEquiv Z
  have hcurve : (fun t : ℝ ↦ (curve t).val.val) = fun t ↦ NormedSpace.exp (t • Y.val.val) := by
    funext t
    change (S.parabolicRealEquiv (S.parabolicRealExp (t • Z))).val.val = _
    rw [S.parabolicRealExp_matrix, map_smul]
    rfl
  apply splitFlagParameterCharacter_hasDerivAt c a ν curve hzero Y
  rw [hcurve]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const Y.val.val (0 : ℝ)

/-- The product of the actual Haar half-modular character and the
determinant parameter has the differential prescribed by the two
algebraic inducing characters. -/
theorem SplitFlagSmoothScheme.normalization_hasDerivAt {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) (Z : Tangent P) :
    let X := lemma47SplitRealParabolicTangent c (S.parabolicRealLieEquiv Z)
    HasDerivAt (fun t : ℝ ↦
      (halfModularCharacter (S.parabolicRealExp (t • Z)) : ℂ) *
        (S.parameterCharacter a ν (S.parabolicRealExp (t • Z)) : ℂ))
      ((lemma47SplitNormalizedData c).halfDensity.differential X +
        (lemma47SplitDeterminantParameters c a ν).differential X) 0 := by
  intro X
  have h := ClassicalFPP.NormalizedParabolic.scalarCharacter_exp_hasDerivAt
    (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ) (contMDiff_halfModularCharacter (I := Chart P)) Z
  rw [S.halfModular_differential_algebraic] at h
  change HasDerivAt (fun t : ℝ ↦ (halfModularCharacter (S.parabolicRealExp (t • Z)) : ℂ))
    ((lemma47SplitNormalizedData c).halfDensity.differential X) 0 at h
  have hprod := h.fun_mul (S.parameterCharacter_hasDerivAt a ν Z)
  apply hprod.congr_deriv
  simp only [zero_smul, S.parabolicRealExp_zero, map_one, Units.val_one, one_mul, mul_one]
  rfl

/-- The actual normalizing character on the real split parabolic. -/
def SplitFlagSmoothScheme.normalizationCharacter {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) : (pt ⟶ (P).X) →* ℂˣ :=
  halfModularCharacter * S.parameterCharacter a ν


/-- The actual Haar half-modular character transported from the smooth real
points to the defining-matrix parabolic. -/
def SplitFlagSmoothScheme.halfModularCharacterReal : symplecticSplitFlagParabolic c →* ℂˣ :=
  halfModularCharacter.comp S.parabolicRealEquiv.symm.toMonoidHom

private def splitFlagRealContinuousMulEquiv (Q : Subobject SpG)
    [IsAffine (Q : Grp (Over Base)).X.left]
    [IsClosedImmersion Q.arrow.hom.hom.left]
    (A : Subgroup (Matrix.symplecticGroup (Fin n) ℝ))
    (e : (pt ⟶ (Q : Grp (Over Base)).X) ≃* A)
    (he : ∀ p, (e p).val = symplecticMatrixPointEquiv ℝ ℝ n (p ≫ Q.arrow.hom.hom)) :
    (pt ⟶ (Q : Grp (Over Base)).X) ≃ₜ* A := by
  let T := (Q : Grp (Over Base))
  let f := Q.arrow ≫ (ρ)
  haveI : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  let : TopologicalSpace (points ℝ T.X.left ℝ) := realPointsTopology T.X.left
  let F (p : pt ⟶ T.X) : Matrix (Fin (n+n)) (Fin (n+n)) ℝ :=
    generalLinearPointHom T.X.left (n+n) ℝ f p
  have hF : IsEmbedding F :=
    (Units.isOpenEmbedding_val (R := Matrix (Fin (n+n)) (Fin (n+n)) ℝ)).isEmbedding.comp
      (isClosedEmbedding_generalLinearRealPointHom T.X.left (n+n) f).isEmbedding
  have hentry (p : pt ⟶ T.X) (i j : Fin n ⊕ Fin n) :
      F p (finSumFinEquiv i) (finSumFinEquiv j) = (e p).val.val i j := by
    rw [he]
    exact symplecticDefiningPoint_entry (p ≫ Q.arrow.hom.hom) i j
  refine
    { toMulEquiv := e
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    exact (hF.continuous.matrix_elem (finSumFinEquiv i) (finSumFinEquiv j)).congr (fun p ↦ hentry p i j)
  · apply hF.isInducing.continuous_iff.mpr
    apply continuous_matrix
    intro i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have hc : Continuous (fun x : A ↦ x.val.val) := continuous_subtype_val.comp continuous_subtype_val
    refine (hc.matrix_elem i j).congr fun x ↦ ?_
    change x.val.val i j = F (e.symm x) (finSumFinEquiv i) (finSumFinEquiv j)
    rw [hentry, e.apply_symm_apply]

/-- The original parabolic scheme and its matrix flag stabilizer have
the same topological group of real points. -/
def SplitFlagSmoothScheme.parabolicRealTopEquiv :
    (pt ⟶ (P).X) ≃ₜ* symplecticSplitFlagParabolic c :=
  splitFlagRealContinuousMulEquiv S.parabolic _ S.parabolicRealEquiv (fun _ ↦ rfl)

/-- The original Levi scheme and its matrix Levi have the same
topological group of real points. -/
def SplitFlagSmoothScheme.leviRealTopEquiv :
    (pt ⟶ (Levi).X) ≃ₜ* ↥(symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c)) :=
  splitFlagRealContinuousMulEquiv S.levi _ S.leviRealEquiv (fun _ ↦ rfl)

/-- The Haar half-modular character on the defining-matrix exponential has
derivative equal to one half of the real parabolic adjoint trace. -/
theorem SplitFlagSmoothScheme.halfModularCharacterReal_hasDerivAt_matrixExp
    (H : lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (curve : ℝ → symplecticSplitFlagParabolic c)
    (hcurve : ∀ t : ℝ, (curve t).val.val = NormedSpace.exp (t • H.val.val)) :
    HasDerivAt (fun t ↦ (S.halfModularCharacterReal (curve t) : ℂ))
      (((LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ H)) / 2 : ℝ) : ℂ) 0 := by
  let Z := S.parabolicRealLieEquiv.symm H
  have hZ : S.parabolicRealLieEquiv Z = H := S.parabolicRealLieEquiv.apply_symm_apply H
  have he (t : ℝ) : S.parabolicRealEquiv.symm (curve t) = S.parabolicRealExp (t • Z) := by
    apply S.parabolicRealEquiv.injective
    rw [S.parabolicRealEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [S.parabolicRealExp_matrix, map_smul, hZ]
    exact hcurve t
  have h := ClassicalFPP.NormalizedParabolic.scalarCharacter_exp_hasDerivAt
    (halfModularCharacter : (pt ⟶ (P).X) →* ℂˣ) (contMDiff_halfModularCharacter (I := Chart P)) Z
  rw [S.halfModular_differential_signed, hZ] at h
  change HasDerivAt (fun t ↦ (halfModularCharacter (S.parabolicRealExp (t • Z)) : ℂ)) _ _ at h
  change HasDerivAt (fun t ↦ (halfModularCharacter (S.parabolicRealEquiv.symm (curve t)) : ℂ)) _ _
  simpa only [he] using h

/-- Normalization is trivial on the unipotent radical of the original
real split parabolic. Each radical point is an exponential, and both
inducing differentials vanish on its logarithm. -/
theorem SplitFlagSmoothScheme.normalizationCharacter_eq_one_on_radical
    {J : Type} [Fintype J] (a : J → ℝ) (ν : J → ℂ) (g : pt ⟶ (P).X)
    (hg : realGroupHom S.retraction g = 1) :
    S.normalizationCharacter a ν g = 1 := by
  obtain ⟨E, hE, hproj⟩ := exists_specializationKernel_realPointsHomeomorph
    (S.retraction ≫ S.sectionHom) S.sectionHom S.retraction rfl S.section_retract
  let u : pt ⟶ (U).X := (E.symm g).1
  have hu : realGroupHom (N).arrow u = g := by
    have h := (hE (E.symm g).1 (E.symm g).2).symm.trans (E.apply_symm_apply g)
    change realGroupHom (N).arrow u * realGroupHom S.sectionHom (E.symm g).2 = g at h
    have he : (E.symm g).2 = (1 : pt ⟶ (Levi).X) := (hproj g).trans hg
    simpa only [he, map_one, mul_one] using h
  let f := ((N).arrow ≫ S.parabolic.arrow) ≫ (ρ)
  let : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  letI := S.radical_unipotent.choose.2.toIsAlgebraicGroup
  obtain ⟨log, _, _, hexp⟩ := exists_smooth_logarithm_of_unipotent (G := U)
    S.radical_unipotent.choose_spec f
  let v : Tangent U := log u
  let i := realGroupHom (N).arrow
  let Z := LieGroups.homLieDifferential (I := Chart U) (J := Chart P) i v
  have hgZ : S.parabolicRealExp Z = g := by
    change lieGroupExp (I := Chart P)
      (LieGroups.homLieDifferential (I := Chart U) (J := Chart P) i v) = g
    calc
      _ = i (lieGroupExp (I := Chart U) v) :=
        (lieGroupExp_naturality i (realGroupHom_smooth (N).arrow) v).symm
      _ = i u := congrArg i (hexp u)
      _ = g := hu
  let X := S.parabolicRealLieEquiv Z
  have hX : X = (S.radicalRealLieEquiv v).val := by
    apply Subtype.ext
    rw [S.parabolicRealLieEquiv_apply, S.radicalRealLieEquiv_apply]
    have h := LieGroups.homLieDifferential_comp (I := Chart U) (J := Chart P) (L := Chart SpG)
      i (realGroupHom S.parabolic.arrow) (realGroupHom_smooth (N).arrow)
      (realGroupHom_smooth S.parabolic.arrow)
    rw [← flagModular_realGroupHom_comp] at h
    exact (congrArg (fun D : Model U →L[ℝ] Model SpG ↦ realSymplecticDefiningLieEquiv n (D v)) h).symm
  have hhalf : (lemma47SplitNormalizedData c).halfDensity.differential
      (lemma47SplitRealParabolicTangent c X) = 0 := by
    obtain ⟨H, hH⟩ := lemma47SplitRadical_exists_surjective_ad c
    obtain ⟨Y, hY⟩ := hH (S.radicalRealLieEquiv v)
    have hb : ⁅H, Y.val⁆ = X := (congrArg Subtype.val hY).trans hX.symm
    rw [lemma47SplitRealParabolicTangent_halfDensity, ← hb, (LieAlgebra.ad ℝ _).map_lie,
      LinearMap.trace_lie, zero_div, Complex.ofReal_zero]
  have hparam : (lemma47SplitDeterminantParameters c a ν).differential
      (lemma47SplitRealParabolicTangent c X) = 0 := by
    have hp : lemma47SplitLeviProjection c X = 0 := by
      rw [hX]
      exact (S.radicalRealLieEquiv v).property
    rw [lemma47SplitRealParabolicTangent_parameter, hp]
    simp
  let F (t : ℝ) := (S.normalizationCharacter a ν (S.parabolicRealExp (t • Z)) : ℂ)
  have hF : HasDerivAt F 0 0 := by
    have h := S.normalization_hasDerivAt a ν Z
    change HasDerivAt F ((lemma47SplitNormalizedData c).halfDensity.differential
      (lemma47SplitRealParabolicTangent c X) + (lemma47SplitDeterminantParameters c a ν).differential
      (lemma47SplitRealParabolicTangent c X)) 0 at h
    simpa only [hhalf, hparam, add_zero] using h
  have h0 : F 0 = 1 := by simp [F, S.parabolicRealExp_zero]
  have hmul (s t : ℝ) : F (s + t) = F s * F t := by
    change (S.normalizationCharacter a ν (lieGroupExp (I := Chart P) ((s + t) • Z)) : ℂ)
      = _ * _
    rw [lieGroupExp_smul_add, map_mul, Units.val_mul] <;> rfl
  have h := oneParameter_complex_eq_exp_of_hasDerivAt_zero F 0 h0 hmul hF 1
  apply Units.ext
  simpa [F, hgZ] using h

/-- Matrix form of the triviality of normalization on the radical. -/
theorem SplitFlagSmoothScheme.normalizationCharacter_eq_one_of_splitFlagLeviRetraction
    {J : Type} [Fintype J] (a : J → ℝ) (ν : J → ℂ) (g : symplecticSplitFlagParabolic c)
    (hg : splitFlagLeviRetraction c g = 1) :
    S.normalizationCharacter a ν (S.parabolicRealEquiv.symm g) = 1 := by
  apply S.normalizationCharacter_eq_one_on_radical a ν
  apply S.leviRealEquiv.injective
  rw [S.retraction_real_apply, S.parabolicRealEquiv.apply_symm_apply, hg, map_one]

/-- The matrix Haar half-modular character times the matrix determinant
parameter character is trivial on the kernel of the Levi projection. -/
theorem SplitFlagSmoothScheme.matrixNormalization_eq_one_on_radical
    {J : Type} [Fintype J] (a : J → ℝ) (ν : J → ℂ) (g : symplecticSplitFlagParabolic c)
    (hg : splitFlagLeviRetraction c g = 1) :
    (S.halfModularCharacterReal * splitFlagParameterCharacter c a ν) g = 1 := by
  have h := S.normalizationCharacter_eq_one_of_splitFlagLeviRetraction a ν g hg
  change halfModularCharacter (S.parabolicRealEquiv.symm g) *
    splitFlagParameterCharacter c a ν (S.parabolicRealEquiv (S.parabolicRealEquiv.symm g)) = 1 at h
  rw [S.parabolicRealEquiv.apply_symm_apply] at h
  exact h

/-- The matrix normalizing character is trivial on the intersection of
the real split parabolic with the original maximal compact group. -/
theorem SplitFlagSmoothScheme.matrixNormalization_eq_one_of_orthogonal
    {J : Type} [Fintype J] (a : J → ℝ) (ν : J → ℂ) (g : symplecticSplitFlagParabolic c)
    (hg : g.val.val.transpose * g.val.val = 1) :
    (S.halfModularCharacterReal * splitFlagParameterCharacter c a ν) g = 1 := by
  let K := originalSymplecticCompactScheme n
  let : CompactSpace (pt ⟶ K.X) := by
    change @CompactSpace (points ℝ K.X.left ℝ) (realPointsTopology K.X.left)
    exact compactSpace_originalCompactRealPoints n
  let k := realGroupHom (originalSymplecticCompactInclusion n)
  let p := realGroupHom S.parabolic.arrow
  let C := k.range.comap p
  have hK : IsCompact (k.range : Set (pt ⟶ (SpG).X)) := by
    change IsCompact (Set.range k)
    exact isCompact_range (continuous_realPoints_postcomp (G := K.X.left) (H := (SpG).X.left)
      (originalSymplecticCompactInclusion n).hom.hom)
  have hp : IsClosedEmbedding p :=
    isClosedEmbedding_realPoints_closedImmersion (H := (P).X.left) (G := (SpG).X.left)
      S.parabolic.arrow.hom.hom
  let : CompactSpace C := isCompact_iff_compactSpace.mp (hp.isCompact_preimage hK)
  let u := S.parabolicRealEquiv.symm g
  have hu : u ∈ C := by
    apply (originalSymplecticCompactInclusion_range_iff n (p u)).mpr
    change (S.parabolicRealEquiv (S.parabolicRealEquiv.symm g)).val.val.transpose *
      (S.parabolicRealEquiv (S.parabolicRealEquiv.symm g)).val.val = 1
    rwa [S.parabolicRealEquiv.apply_symm_apply]
  have hδ : halfModularCharacter u = 1 :=
    halfModularCharacter_eq_one_of_compact C.subtype continuous_subtype_val ⟨u, hu⟩
  change halfModularCharacter u * splitFlagParameterCharacter c a ν g = 1
  rw [hδ, splitFlagParameterCharacter_eq_one_of_orthogonal c a ν g hg, mul_one]


/-- The determinant parameter is smooth on the real points of the
original split flag parabolic. -/
theorem SplitFlagSmoothScheme.parameterCharacter_smooth {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) :
    ContMDiff (Chart P) 𝓘(ℝ, ℂ) ∞ (S.parameterCharacter a ν) := by
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
  apply Units.isOpenEmbedding_val.continuous_iff.mpr
  change Continuous (fun p : pt ⟶ (P).X ↦
    (splitFlagParameterCharacter c a ν (S.parabolicRealEquiv p) : ℂ))
  simp only [splitFlagParameterCharacter_apply]
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (Complex.continuous_ofReal.comp
      (splitFlagGradeLogAbsDet_continuous c (a j) S.parabolicRealEquiv S.continuous_definingMatrix)))

/-- The product of the Haar half-modular character and the determinant
parameter is smooth on the real split parabolic. -/
theorem SplitFlagSmoothScheme.normalizationCharacter_smooth {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) :
    ContMDiff (Chart P) 𝓘(ℝ, ℂ) ∞ (S.normalizationCharacter a ν) :=
  (contMDiff_halfModularCharacter (I := Chart P)).mul (S.parameterCharacter_smooth a ν)

/-- The inverse normalization acting on the inducing fibre is a smooth
complex scalar function. -/
theorem SplitFlagSmoothScheme.normalizationCharacter_inverse_smooth {J : Type} [Fintype J]
    (a : J → ℝ) (ν : J → ℂ) :
    ContMDiff (Chart P) 𝓘(ℝ, ℂ) ∞ (fun p ↦ (↑((S.normalizationCharacter a ν p)⁻¹) : ℂ)) :=
  Units.contMDiff_val.comp (S.normalizationCharacter_smooth a ν).inv

/-- On the real Levi scheme, the inverse intermediate normalization
and the translated restriction of a smooth ambient section give a smooth
section in the inducing fibre. -/
theorem SplitFlagSmoothScheme.normalizedLeviRestriction_smooth
    {J : Type} [Fintype J] (a : J → ℝ) (ν : J → ℂ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    (f : Matrix.symplecticGroup (Fin n) ℝ → V)
    (hf : ContMDiff (Chart SpG) 𝓘(ℝ, V) ∞
      (fun g : pt ⟶ (SpG).X ↦ f (symplecticMatrixPointEquiv ℝ ℝ n g)))
    (g : pt ⟶ (SpG).X) :
    let χ := S.halfModularCharacterReal * splitFlagParameterCharacter c a ν
    let j : ↥(symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c)) →*
        symplecticSplitFlagParabolic c := Subgroup.inclusion inf_le_left
    ContMDiff (Chart Levi) 𝓘(ℝ, V) ∞
      (fun l : pt ⟶ (Levi).X ↦ (↑((χ (j (S.leviRealEquiv l)))⁻¹) : ℂ) •
        f ((S.leviRealEquiv l).val * symplecticMatrixPointEquiv ℝ ℝ n g)) := by
  intro χ j
  have hj (l : pt ⟶ (Levi).X) :
      j (S.leviRealEquiv l) = S.parabolicRealEquiv (realGroupHom S.sectionHom l) := by
    apply Subtype.ext
    change symplecticMatrixPointEquiv ℝ ℝ n (l ≫ S.levi.arrow.hom.hom) =
      symplecticMatrixPointEquiv ℝ ℝ n ((l ≫ S.sectionHom.hom.hom) ≫ S.parabolic.arrow.hom.hom)
    rw [Category.assoc, ← Grp.comp_hom_hom, S.section_over]
  have hχ (p : pt ⟶ (P).X) : χ (S.parabolicRealEquiv p) = S.normalizationCharacter a ν p := by
    change halfModularCharacter (S.parabolicRealEquiv.symm (S.parabolicRealEquiv p)) *
      S.parameterCharacter a ν p = halfModularCharacter p * S.parameterCharacter a ν p
    rw [S.parabolicRealEquiv.symm_apply_apply]
  have hscalar := (S.normalizationCharacter_inverse_smooth a ν).comp
    (realGroupHom_smooth S.sectionHom)
  have hv := hf.comp ((contMDiff_mul_right (a := g)).comp
    (realGroupHom_smooth S.levi.arrow))
  let m : ℂ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℂ
  refine ((m.contMDiff.comp hscalar).clm_apply hv).congr fun l ↦ ?_
  rw [hj, hχ]
  change _ = (↑((S.normalizationCharacter a ν (realGroupHom S.sectionHom l))⁻¹) : ℂ) •
    f (symplecticMatrixPointEquiv ℝ ℝ n (realGroupHom S.levi.arrow l * g))
  rw [map_mul] <;> rfl

section RelativeModularCharacter

set_option linter.style.haveILetI false

local notation "Flag" => symplecticSplitFlagParabolic
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "SpR" => Matrix.symplecticGroup (Fin n) ℝ

private local instance splitFlagMatrixTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (Matrix.symplecticGroup (Fin n) ℝ) := by
  let f := (Matrix.symplecticGroup (Fin n) ℝ).subtype.toHomUnits
  apply Topology.IsInducing.topologicalGroup f
  have h : Topology.IsEmbedding
      ((fun x : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ ↦
        (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) ∘ f) :=
    Topology.IsEmbedding.subtypeVal
  exact (Units.isOpenEmbedding_val.isEmbedding.of_comp_iff.mp h).isInducing

private theorem flagModularSecondCountableOfSubobject (Q : Subobject SpG)
    [IsClosedImmersion Q.arrow.hom.hom.left] :
    SecondCountableTopology (pt ⟶ (Q : Grp (Over Base)).X) := by
  let f := Q.arrow ≫ (ρ)
  haveI : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  exact flagModularSecondCountable f

private theorem splitFlagHalfModularReal_eq_intrinsic [LocallyCompactSpace (Flag c)] (p : Flag c) :
    S.halfModularCharacterReal p = halfModularCharacter p := by
  letI : SecondCountableTopology (pt ⟶ (P).X) := flagModularSecondCountableOfSubobject S.parabolic
  letI : SecondCountableTopology (Flag c) := S.parabolicRealTopEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  exact (NormalizedParabolic.halfModularCharacter_equiv S.parabolicRealTopEquiv.symm p)

include S in
private theorem splitFlagLeviHalfModular_eq_one [LocallyCompactSpace ↥(Flag c ⊓ Flag (-c))]
    (l : ↥(Flag c ⊓ Flag (-c))) : (halfModularCharacter l : ℂˣ) = 1 := by
  letI : SecondCountableTopology (pt ⟶ (Levi).X) := flagModularSecondCountableOfSubobject S.levi
  letI : SecondCountableTopology ↥(Flag c ⊓ Flag (-c)) :=
    S.leviRealTopEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  rw [← NormalizedParabolic.halfModularCharacter_equiv S.leviRealTopEquiv.symm l]
  apply Units.ext
  rw [halfModularCharacter_coe, S.levi_modularCharacter_eq_one]
  simp

omit S in
/-- The relative half-modular character of two nested real split flags
is the intrinsic half-modular character on the parabolic cut out in the
coarser Levi. -/
theorem SplitFlagSmoothScheme.halfModularCharacterReal_refinement
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j) :
    let L := Flag y ⊓ Flag (-y)
    let D := (Flag x).comap L.subtype
    ∀ [LocallyCompactSpace ↥D] (d : D),
      X.halfModularCharacterReal ⟨d.val.val, d.property⟩ =
        Y.halfModularCharacterReal ⟨d.val.val, d.val.property.1⟩ * halfModularCharacter d := by
  intro L D _ d
  let r := splitFlagLeviRetraction y
  let B := D.comap r
  let N₀ := r.ker
  have hB : (Flag x).comap (Flag y).subtype = B :=
    splitFlag_refined_eq_comap_leviRetraction x y hmono
  have hxy : Flag x ≤ Flag y := fun g hg i j h ↦
    hg (neg_lt_neg (hmono i j (neg_lt_neg_iff.mp h)))
  let eB : B ≃ₜ* Flag x :=
    { toFun := fun p ↦ ⟨p.val.val, hB.ge p.property⟩
      invFun := fun p ↦ ⟨⟨p.val, hxy p.property⟩, hB.le p.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  letI : LocallyCompactSpace (Flag x) := X.parabolicRealTopEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  letI : LocallyCompactSpace (Flag y) := Y.parabolicRealTopEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  letI : LocallyCompactSpace ↥L := Y.leviRealTopEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  letI : LocallyCompactSpace ↥B := eB.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have hN : IsClosed (N₀ : Set (Flag y)) :=
    isClosed_singleton.preimage (continuous_splitFlagLeviRetraction y)
  letI : LocallyCompactSpace ↥N₀ := hN.locallyCompactSpace
  letI : SecondCountableTopology (pt ⟶ (Y.levi : Grp (Over Base)).X) :=
    flagModularSecondCountableOfSubobject Y.levi
  letI : SecondCountableTopology ↥L := Y.leviRealTopEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (pt ⟶ (X.parabolic : Grp (Over Base)).X) :=
    flagModularSecondCountableOfSubobject X.parabolic
  letI : SecondCountableTopology (Flag x) :=
    X.parabolicRealTopEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology ↥B := eB.toHomeomorph.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (pt ⟶ (Y.parabolic : Grp (Over Base)).X) :=
    flagModularSecondCountableOfSubobject Y.parabolic
  letI : SecondCountableTopology (Flag y) :=
    Y.parabolicRealTopEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology ↥N₀ := TopologicalSpace.Subtype.secondCountableTopology _
  let j : L →* Flag y := Subgroup.inclusion inf_le_left
  have hj : Function.LeftInverse r j := splitFlagLeviRetraction_retraction y
  have hn (p : Flag y) (u : N₀) : p * u.val * p⁻¹ ∈ N₀ := by
    change r (p * u.val * p⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show r u.val = 1 from u.property, mul_one, mul_inv_cancel]
  let a (l : L) : N₀ ≃ₜ* N₀ :=
    { toFun := fun z ↦ ⟨j l * z.val * (j l)⁻¹, hn (j l) z⟩
      invFun := fun z ↦ ⟨(j l)⁻¹ * z.val * ((j l)⁻¹)⁻¹, hn (j l)⁻¹ z⟩
      left_inv := fun z ↦ Subtype.ext (by dsimp; group)
      right_inv := fun z ↦ Subtype.ext (by dsimp; group)
      map_mul' := fun u v ↦ Subtype.ext (by dsimp; group)
      continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }
  have ha (l : L) (u : N₀) : j l * u.val = (a l u).val * j l := by
    change _ = (j l * u.val * (j l)⁻¹) * j l
    rw [mul_assoc (j l * u.val), inv_mul_cancel, mul_one]
  have hm := NormalizedParabolic.halfModularCharacter_split_comap N₀.subtype j r
    (fun u ↦ u.property) hj (splitFlagLeviProduct y) (fun n l ↦ rfl) a ha D d
  let jd : B := ⟨j d.val, by change r (j d.val) ∈ D; rw [hj]; exact d.property⟩
  have he : halfModularCharacter (eB jd) = halfModularCharacter jd :=
    NormalizedParabolic.halfModularCharacter_equiv eB jd
  have hm' : (halfModularCharacter jd : ℂˣ) * halfModularCharacter d.val =
      halfModularCharacter (j d.val) * halfModularCharacter d := hm
  have hLev : (halfModularCharacter d.val : ℂˣ) = 1 :=
    splitFlagLeviHalfModular_eq_one Y d.val
  rw [hLev, mul_one] at hm'
  calc
    _ = halfModularCharacter (eB jd) := splitFlagHalfModularReal_eq_intrinsic X _
    _ = halfModularCharacter jd := he
    _ = halfModularCharacter (j d.val) * halfModularCharacter d := hm'
    _ = _ := congrArg (fun z : ℂˣ ↦ z * halfModularCharacter d)
      (splitFlagHalfModularReal_eq_intrinsic Y (j d.val)).symm

/-- The relative parabolic is a closed subgroup of the coarser real Levi. -/
theorem SplitFlagSmoothScheme.locallyCompactSpace_relativeParabolic {y : Fin n → ℝ}
    (Y : SplitFlagSmoothScheme y) (x : Fin n → ℝ) :
    LocallyCompactSpace ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype) := by
  let L := Flag y ⊓ Flag (-y)
  let D := (Flag x).comap L.subtype
  letI : LocallyCompactSpace ↥L :=
    Y.leviRealTopEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have hD : IsClosed (D : Set ↥L) := by
    exact (isClosed_setOfPred_blockTriangular (b := fun i ↦ -w x i)).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  exact hD.locallyCompactSpace

/-- The intrinsic normalizing character of the parabolic induced by the
finer flag in the Levi subgroup of the coarser flag. -/
def SplitFlagSmoothScheme.relativeHalfModularCharacter {y : Fin n → ℝ}
    (Y : SplitFlagSmoothScheme y) (x : Fin n → ℝ) :
    ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype) →* ℂˣ :=
  letI := Y.locallyCompactSpace_relativeParabolic x
  halfModularCharacter

/-- The relative normalizing character is the quotient of the two
ambient half-modular characters on the relative parabolic. -/
theorem SplitFlagSmoothScheme.halfModularCharacterReal_refinement_intrinsic
    {x y : Fin n → ℝ} (X : SplitFlagSmoothScheme x) (Y : SplitFlagSmoothScheme y)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (d : ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype)) :
    X.halfModularCharacterReal ⟨d.val.val, d.property⟩ =
      Y.halfModularCharacterReal ⟨d.val.val, d.val.property.1⟩ *
        Y.relativeHalfModularCharacter x d := by
  letI := Y.locallyCompactSpace_relativeParabolic x
  exact X.halfModularCharacterReal_refinement Y hmono d

/-- On the inclusion of one factor in product coordinates for the
relative parabolic, the relative normalizing character is the
normalizing character of that factor. -/
theorem SplitFlagSmoothScheme.relativeHalfModularCharacter_mulSingle
    {x y : Fin n → ℝ} (Y : SplitFlagSmoothScheme y)
    {R J : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [LocallyCompactSpace R]
    [T2Space R] [SecondCountableTopology R] [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, IsTopologicalGroup (G j)] [∀ j, LocallyCompactSpace (G j)]
    [∀ j, T2Space (G j)] [∀ j, SecondCountableTopology (G j)]
    (E : (R × ∀ j, G j) ≃ₜ* ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype))
    (j : J) (g : G j) :
    Y.relativeHalfModularCharacter x (E (1, Pi.mulSingle j g)) = halfModularCharacter g := by
  letI := Y.locallyCompactSpace_relativeParabolic x
  letI : SecondCountableTopology ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype) :=
    E.symm.toHomeomorph.isEmbedding.secondCountableTopology
  change (halfModularCharacter (E (1, Pi.mulSingle j g)) : ℂˣ) = halfModularCharacter g
  rw [NormalizedParabolic.halfModularCharacter_equiv E, NormalizedParabolic.halfModularCharacter_prod,
    map_one, one_mul, NormalizedParabolic.halfModularCharacter_pi_mulSingle]

end RelativeModularCharacter

end ClassicalFPP.SectionFour
