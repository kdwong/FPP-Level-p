import ClassicalFPP.SectionFourSplitFlagSchemeTangent

/-! The infinitesimal matrices of the unipotent radical of a symplectic flag. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Dpt" => specOver ℝ (DualNumber ℝ)
local notation "aug" => specOverHom ℝ (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "Ax" => Fin n ⊕ Fin n
local notation "P" => (S.parabolic : Grp (Over Base))
local notation "r" => (S.retraction ≫ S.sectionHom)
local notation "N" => equalizerSubobject r (0 : P ⟶ P)
local notation "U" => (N : Grp (Over Base))
local notation "iU" => ((N).arrow ≫ S.parabolic.arrow)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c

private theorem radical_points_iff (B : Type) [CommRing B] [Algebra ℝ B] (y : specOver ℝ B ⟶ (P).X) :
    y ∈ subgroupSchemePoints P N (specOver ℝ B) ↔
      ∀ i k : Ax, w i = w k →
        (symplecticMatrixPointEquiv ℝ B n (y ≫ S.parabolic.arrow.hom.hom)).val i k =
          (1 : Matrix Ax Ax B) i k := by
  rw [mem_subgroupSchemePoints_equalizer_iff]
  have hzero : y ≫ (0 : P ⟶ P).hom.hom = 1 := by
    change y ≫ (toUnit _ ≫ η) = _
    rw [comp_toUnit_assoc]
    rfl
  rw [hzero]
  let E := symplecticMatrixPointEquiv ℝ B n
  have hproj : (y ≫ (r).hom.hom) ≫ S.parabolic.arrow.hom.hom =
      y ≫ (S.retraction ≫ S.levi.arrow).hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc, S.section_over]
  constructor
  · intro hy i k hik
    have h := S.retraction_entries B y i k
    rw [← hproj, hy, MonObj.one_comp, map_one, if_pos hik] at h
    exact h.symm
  · intro hy
    apply subgroupSchemePoints_injective SpG S.parabolic (specOver ℝ B)
    change (y ≫ (r).hom.hom) ≫ S.parabolic.arrow.hom.hom =
      (1 : specOver ℝ B ⟶ (P).X) ≫ S.parabolic.arrow.hom.hom
    rw [hproj, MonObj.one_comp]
    apply E.injective
    rw [map_one]
    apply Subtype.ext
    ext i k
    rw [S.retraction_entries]
    by_cases hik : w i = w k
    · exact (if_pos hik).trans (hy i k hik)
    · exact (if_neg hik).trans (Matrix.one_apply_ne (fun h ↦ hik (congrArg w h))).symm

/-- An identity tangent factors through the unipotent radical if and only
if every nonzero infinitesimal matrix entry strictly raises the signed
weight. -/
theorem SplitFlagSmoothScheme.radical_tangent_factor_iff
    (p : {p : Dpt ⟶ (SpG).X // aug ≫ p = 1}) :
    (∃ q : Dpt ⟶ (U).X, q ≫ (iU).hom.hom = p.val) ↔
      ∀ i k : Ax, w i ≤ w k → (symplecticTangentMatrixEquiv ℝ ℝ n p).val i k = 0 := by
  let A := (symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n p.val).val
  let X := symplecticTangentMatrixEquiv ℝ ℝ n p
  have hf (i k : Ax) : (A i k).fst = (1 : Matrix Ax Ax ℝ) i k := by
    have h := symplecticMatrixPointEquiv_precomp ℝ (DualNumber ℝ) n (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p.val
    change (symplecticMatrixPointEquiv ℝ ℝ n (aug ≫ p.val)).val =
      A.map (TrivSqZeroExt.fstHom ℝ ℝ ℝ) at h
    rw [p.property, map_one] at h
    exact congrArg (fun M : Matrix Ax Ax ℝ ↦ M i k) h.symm
  have hs (i k : Ax) : (A i k).snd = X.val i k := rfl
  constructor
  · rintro ⟨q, hq⟩ i k hik
    have hy : (q ≫ (N).arrow.hom.hom) ≫ S.parabolic.arrow.hom.hom = p.val := by
      rwa [Category.assoc, ← Grp.comp_hom_hom]
    rcases lt_or_eq_of_le hik with hlt | heq
    · have hpres := (S.tangent_factor_iff p).mp ⟨_, hy⟩
      exact hpres (neg_lt_neg hlt)
    · have hN : q ≫ (N).arrow.hom.hom ∈ subgroupSchemePoints P N Dpt :=
        (mem_subgroupSchemePoints_iff P N Dpt _).mpr ⟨q, rfl⟩
      have h := (radical_points_iff S (DualNumber ℝ) _).mp hN i k heq
      rw [hy] at h
      change A i k = _ at h
      rw [← hs, h]
      by_cases h : i = k <;> simp [Matrix.one_apply, h]
  · intro h
    have hp : X ∈ lemma47SplitParabolicMatrixLie (S := ℝ) c := by
      intro i k hlt
      exact h i k (neg_lt_neg_iff.mp hlt).le
    obtain ⟨y, hy⟩ := (S.tangent_factor_iff p).mpr hp
    have hN : y ∈ subgroupSchemePoints P N Dpt := by
      apply (radical_points_iff S (DualNumber ℝ) y).mpr
      intro i k heq
      rw [hy]
      change A i k = _
      apply TrivSqZeroExt.ext
      · rw [hf]
        by_cases h : i = k <;> simp [Matrix.one_apply, h]
      · rw [hs, h i k heq.le]
        by_cases h : i = k <;> simp [Matrix.one_apply, h]
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff P N Dpt _).mp hN
    exact ⟨q, by rw [Grp.comp_hom_hom, ← Category.assoc, hq, hy]⟩


attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra

local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

private local instance flagRadicalAmbientSmooth (d : ℕ) : Smooth (symplecticGroupScheme ℝ d).X.hom :=
  symplecticGroupScheme_smooth ℝ d

private local instance flagRadicalSmooth : Smooth (U).X.hom := S.radical_unipotent.choose.2.1

private local instance flagRadicalAffine : IsAffine (U).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  let : IsClosedImmersion (N).arrow.hom.hom.left := S.radical_unipotent.choose.1
  exact isAffine_of_isAffineHom ((N).arrow.hom.hom.left ≫ S.parabolic.arrow.hom.hom.left)

private theorem flagRealPointTangent_natural {A B : Grp (Over Base)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine B.X.left] [Smooth B.X.hom]
    (f : A ⟶ B) (X : Tangent A) :
    (realPointTangent B.X.left (1 : pt ⟶ B.X)
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart B) (realGroupHom f) X)).val =
      (realPointTangent A.X.left (1 : pt ⟶ A.X) X).val ≫ f.hom.hom := by
  let g := f.hom.hom.left
  let : g.IsOver Base := ⟨f.hom.hom.w⟩
  let : IsMonHom (g.asOver Base) := by
    change IsMonHom f.hom.hom
    infer_instance
  have h := realPointTangent_natural A.X.left g (1 : pt ⟶ A.X) X
  have h₁ : realPointsMap g (1 : points ℝ A.X.left ℝ) = 1 := (realPointsMap g).map_one
  rw [h₁] at h
  exact h

/-- The image of the real radical differential consists of the
symplectic infinitesimal matrices whose nonzero entries strictly raise
the signed weight. -/
theorem SplitFlagSmoothScheme.radicalRealTangent_mem_iff (X : Tangent SpG) :
    X ∈ (LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG)
      (realGroupHom iU)).toLinearMap.range ↔
      ∀ i k : Ax, w i ≤ w k → (realSymplecticTangentMatrixEquiv n X).val i k = 0 := by
  let z := realPointTangent (SpG).X.left (1 : pt ⟶ (SpG).X) X
  let D := LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG) (realGroupHom iU)
  have hn (v : Tangent U) := flagRealPointTangent_natural iU v
  change X ∈ D.toLinearMap.range ↔
    ∀ i k : Ax, w i ≤ w k → (symplecticTangentMatrixEquiv ℝ ℝ n z).val i k = 0
  rw [← S.radical_tangent_factor_iff z]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (hn v).symm⟩
  · rintro ⟨q, hq⟩
    have : Mono (iU).hom.hom := inferInstanceAs (Mono ((Grp.forget (Over Base)).map iU))
    have h₁ : points.map ℝ (U).X.left (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q = 1 := by
      apply (cancel_mono (iU).hom.hom).mp
      change (aug ≫ q) ≫ (iU).hom.hom = (1 : pt ⟶ (U).X) ≫ (iU).hom.hom
      rw [Category.assoc, hq, MonObj.one_comp]
      exact z.property
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one (U).X.left ⟨q, h₁⟩
    refine ⟨v, ?_⟩
    apply injective_realPointTangent_one (SpG).X.left
    apply Subtype.ext
    exact (hn v).trans ((congrArg (fun z ↦ z.val ≫ (iU).hom.hom) hv).trans hq)


/-- The Lie algebra of the actual real unipotent radical is identified
with the kernel of the Levi projection in signed matrix coordinates. -/
def SplitFlagSmoothScheme.radicalRealLieEquiv :
    Tangent U ≃ₗ⁅ℝ⁆ (lemma47SplitLeviProjection (S := ℝ) c).ker := by
  let d := LieGroups.homLieHom (I := Chart U) (J := Chart SpG)
    (realGroupHom iU) (realGroupHom_smooth iU)
  let E := realSymplecticDefiningLieEquiv n
  let F := E.toLieHom.comp d
  let p := lemma47SplitParabolicMatrixLie (S := ℝ) c
  let q := lemma47SplitLeviProjection (S := ℝ) c
  have hF (v : Tangent U) (i k : Ax) (hik : w i ≤ w k) : (F v).val i k = 0 :=
    (S.radicalRealTangent_mem_iff (d v)).mp ⟨v, rfl⟩ i k hik
  have hp (v : Tangent U) : F v ∈ p := fun i k h ↦ hF v i k (neg_lt_neg_iff.mp h).le
  let f : Tangent U →ₗ⁅ℝ⁆ p :=
    { toLinearMap := F.toLinearMap.codRestrict p.toSubmodule hp
      map_lie' := fun {X Y} ↦ Subtype.ext (F.map_lie X Y) }
  have hq (v : Tangent U) : f v ∈ q.ker := (lemma47SplitLeviProjection_ker c (f v)).mpr (hF v)
  let g : Tangent U →ₗ⁅ℝ⁆ q.ker :=
    { toLinearMap := f.toLinearMap.codRestrict q.ker.toSubmodule hq
      map_lie' := fun {X Y} ↦ Subtype.ext (f.map_lie X Y) }
  apply LieEquiv.ofBijective g
  constructor
  · have hi : Function.Injective (realGroupHom iU) :=
      (subgroupSchemePoints_injective SpG S.parabolic pt).comp
        (subgroupSchemePoints_injective P N pt)
    let : Finite (realGroupHom iU).ker := by
      rw [(realGroupHom iU).ker_eq_bot_iff.mpr hi]
      infer_instance
    have hd : Function.Injective d :=
      injective_mfderiv_of_finite_ker (realGroupHom iU) (realGroupHom_smooth iU)
    exact fun X Y h ↦ hd (E.injective (congrArg (fun z : q.ker ↦ z.val.val) h))
  · intro y
    let X := E.symm y.val.val
    have hy := (lemma47SplitLeviProjection_ker c y.val).mp y.property
    have hX : ∀ i k : Ax, w i ≤ w k → (realSymplecticTangentMatrixEquiv n X).val i k = 0 := by
      rw [← realSymplecticDefiningLieEquiv_apply, E.apply_symm_apply]
      exact hy
    obtain ⟨v, hv⟩ := (S.radicalRealTangent_mem_iff X).mpr hX
    exact ⟨v, Subtype.ext (Subtype.ext ((congrArg E hv).trans (E.apply_symm_apply y.val.val)))⟩

/-- The radical Lie algebra comparison is the differential of the
original inclusion in the signed defining coordinates. -/
theorem SplitFlagSmoothScheme.radicalRealLieEquiv_apply (X : Tangent U) :
    (S.radicalRealLieEquiv X).val.val = realSymplecticDefiningLieEquiv n
      (LieGroups.homLieDifferential (I := Chart U) (J := Chart SpG)
        (realGroupHom iU) X) := rfl


private local instance flagRetractionParabolicAffine : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

private local instance flagRetractionParabolicSmooth : Smooth (P).X.hom := S.parabolic_smooth

/-- The differential of the actual Levi retraction has the matrix of the
signed block-diagonal projection. -/
theorem SplitFlagSmoothScheme.retractionRealTangent_eq (X : Tangent P) :
    realSymplecticDefiningLieEquiv n
      (LieGroups.homLieDifferential (I := Chart P) (J := Chart SpG)
        (realGroupHom (S.retraction ≫ S.levi.arrow)) X) =
      (lemma47SplitLeviProjection c (S.parabolicRealLieEquiv X)).val := by
  let z := (realPointTangent (P).X.left (1 : pt ⟶ (P).X) X).val
  let Q := symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n
  have he (i k : Ax) :
      (S.parabolicRealLieEquiv X).val.val i k = ((Q (z ≫ S.parabolic.arrow.hom.hom)).val i k).snd := by
    rw [S.parabolicRealLieEquiv_apply, realSymplecticDefiningLieEquiv_apply]
    change ((Q (realPointTangent (SpG).X.left (1 : pt ⟶ (SpG).X)
      (LieGroups.homLieDifferential (I := Chart P) (J := Chart SpG)
        (realGroupHom S.parabolic.arrow) X)).val).val i k).snd = _
    rw [flagRealPointTangent_natural S.parabolic.arrow X]
  apply Subtype.ext
  ext i k
  rw [realSymplecticDefiningLieEquiv_apply]
  change ((Q (realPointTangent (SpG).X.left (1 : pt ⟶ (SpG).X)
    (LieGroups.homLieDifferential (I := Chart P) (J := Chart SpG)
      (realGroupHom (S.retraction ≫ S.levi.arrow)) X)).val).val i k).snd =
    if w i = w k then (S.parabolicRealLieEquiv X).val.val i k else 0
  rw [flagRealPointTangent_natural (S.retraction ≫ S.levi.arrow) X, he]
  have h := S.retraction_entries (DualNumber ℝ) z i k
  by_cases hik : w i = w k
  · rw [if_pos hik] at h ⊢
    exact congrArg TrivSqZeroExt.snd h
  · rw [if_neg hik] at h ⊢
    exact congrArg TrivSqZeroExt.snd h

end ClassicalFPP.SectionFour
