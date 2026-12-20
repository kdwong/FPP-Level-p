import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import ClassicalFPP.SectionFourSplitFlagSmoothScheme
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRealTangentMatrices
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation

/-! The infinitesimal flag condition on the smooth symplectic parabolic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Scheme
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Dpt" => specOver ℝ (DualNumber ℝ)
local notation "aug" => specOverHom ℝ (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
local notation "G" => symplecticGroupScheme ℝ n
local notation "Ax" => Fin n ⊕ Fin n

/-- An identity tangent of the ambient symplectic scheme factors through
the flag parabolic precisely when its infinitesimal matrix preserves the flag. -/
theorem SplitFlagSmoothScheme.tangent_factor_iff
    (p : {p : Dpt ⟶ (G).X // aug ≫ p = 1}) :
    (∃ q : Dpt ⟶ (S.parabolic : Grp (Over Base)).X, q ≫ S.parabolic.arrow.hom.hom = p.val) ↔
      symplecticTangentMatrixEquiv ℝ ℝ n p ∈ lemma47SplitParabolicMatrixLie (S := ℝ) c := by
  let A := (symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n p.val).val
  let X := symplecticTangentMatrixEquiv ℝ ℝ n p
  let w := fun i ↦ -(OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i)
  rw [← mem_subgroupSchemePoints_iff G S.parabolic Dpt, S.parabolic_matrix (DualNumber ℝ)]
  change A.BlockTriangular w ↔ X.val.BlockTriangular w
  have hf (i k : Ax) : (A i k).fst = (1 : Matrix Ax Ax ℝ) i k := by
    have h := symplecticMatrixPointEquiv_precomp ℝ (DualNumber ℝ) n (TrivSqZeroExt.fstHom ℝ ℝ ℝ) p.val
    change (symplecticMatrixPointEquiv ℝ ℝ n (aug ≫ p.val)).val = A.map (TrivSqZeroExt.fstHom ℝ ℝ ℝ) at h
    rw [p.property, map_one] at h
    exact congrArg (fun M : Matrix Ax Ax ℝ ↦ M i k) h.symm
  change (∀ ⦃i k⦄, w k < w i → A i k = 0) ↔ (∀ ⦃i k⦄, w k < w i → X.val i k = 0)
  constructor
  · intro h i k hik
    exact congrArg TrivSqZeroExt.snd (h hik)
  · intro h i k hik
    apply TrivSqZeroExt.ext
    · exact (hf i k).trans (Matrix.one_apply_ne (fun he ↦ hik.ne (congrArg w he.symm)))
    · exact h hik

attribute [local instance] filtrationSchemeOver filtrationSchemeGrpObj

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

private local instance flagSchemePointTopology (Q : Grp (Over Base)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left

/-- The defining matrix of a real point of the smooth split flag
parabolic is continuous in its real-points topology. -/
theorem SplitFlagSmoothScheme.continuous_definingMatrix :
    Continuous (fun p : pt ⟶ (S.parabolic : Grp (Over Base)).X ↦
      (S.parabolicRealEquiv p).val.val) := by
  let PG := (S.parabolic : Grp (Over Base))
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  let : IsAffine PG.X.left := isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left
  let : TopologicalSpace (points ℝ PG.X.left ℝ) := realPointsTopology PG.X.left
  let f := S.parabolic.arrow ≫ bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
  have hf := Units.continuous_val.comp (continuous_generalLinearRealPointHom PG.X.left (n + n) f)
  apply continuous_matrix
  intro i j
  refine (hf.matrix_elem (finSumFinEquiv i) (finSumFinEquiv j)).congr fun p ↦ ?_
  change (generalLinearPointHom PG.X.left (n + n) ℝ f p : Matrix _ _ ℝ)
      (finSumFinEquiv i) (finSumFinEquiv j) = _
  exact symplecticDefiningPoint_entry (p ≫ S.parabolic.arrow.hom.hom) i j

private local instance flagSchemePointSmooth (Q : Grp (Over Base)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Base) := inferInstanceAs (Smooth Q.X.hom)

private local instance flagSchemePointCharts (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : ChartedSpace (Model Q) (pt ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left

private local instance flagSchemePointLieGroup (Q : Grp (Over Base))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : LieGroup (Chart Q) ∞ (pt ⟶ Q.X) :=
  realPoints_lieGroup Q.X.left

private local instance flagAmbientSmooth (n : ℕ) : Smooth (symplecticGroupScheme ℝ n).X.hom :=
  symplecticGroupScheme_smooth ℝ n

private local instance flagParabolicSmooth : Smooth ((S.parabolic : Grp (Over Base)).X.hom) :=
  S.parabolic_smooth

private local instance flagParabolicAffine : IsAffine ((S.parabolic : Grp (Over Base)).X.left) := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

/-- The differential of the scheme inclusion has image exactly the real
Lie algebra of infinitesimal matrices preserving the signed split flag. -/
theorem SplitFlagSmoothScheme.realTangent_mem_iff (X : Tangent G) :
    X ∈ (LieGroups.homLieDifferential (I := Chart (S.parabolic : Grp (Over Base))) (J := Chart G)
      (realGroupHom S.parabolic.arrow)).toLinearMap.range ↔
      realSymplecticTangentMatrixEquiv n X ∈ lemma47SplitParabolicMatrixLie (S := ℝ) c := by
  let Q : Grp (Over Base) := S.parabolic
  let i : Q ⟶ G := S.parabolic.arrow
  let z := realPointTangent (G).X.left (1 : pt ⟶ (G).X) X
  let D := LieGroups.homLieDifferential (I := Chart Q) (J := Chart G) (realGroupHom i)
  have hn (v : Tangent Q) :
      (realPointTangent (G).X.left (1 : pt ⟶ (G).X) (D v)).val =
        (realPointTangent Q.X.left (1 : pt ⟶ Q.X) v).val ≫ i.hom.hom := by
    let f := i.hom.hom.left
    let : f.IsOver Base := ⟨i.hom.hom.w⟩
    let : IsMonHom (f.asOver Base) := by
      change IsMonHom i.hom.hom
      infer_instance
    have h := realPointTangent_natural Q.X.left f (1 : pt ⟶ Q.X) v
    have h₁ : realPointsMap f (1 : points ℝ Q.X.left ℝ) = 1 := (realPointsMap f).map_one
    rw [h₁] at h
    exact h
  change X ∈ D.toLinearMap.range ↔ symplecticTangentMatrixEquiv ℝ ℝ n z ∈ _
  rw [← S.tangent_factor_iff z]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (hn v).symm⟩
  · rintro ⟨q, hq⟩
    have : Mono i.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over Base)).map S.parabolic.arrow))
    have h₁ : points.map ℝ Q.X.left (TrivSqZeroExt.fstHom ℝ ℝ ℝ) q = 1 := by
      apply (cancel_mono i.hom.hom).mp
      change (aug ≫ q) ≫ i.hom.hom = (1 : pt ⟶ Q.X) ≫ i.hom.hom
      rw [Category.assoc, hq, MonObj.one_comp]
      exact z.property
    obtain ⟨v, hv⟩ := surjective_realPointTangent_one Q.X.left ⟨q, h₁⟩
    refine ⟨v, ?_⟩
    apply injective_realPointTangent_one (G).X.left
    apply Subtype.ext
    exact (hn v).trans ((congrArg (fun z ↦ z.val ≫ i.hom.hom) hv).trans hq)

private local instance flagSchemePointT2 (Q : Grp (Over Base)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left

private local instance flagMatrixComplete (k : ℕ) : CompleteSpace (Matrix (Fin k) (Fin k) ℝ) :=
  FiniteDimensional.complete ℝ _

private local instance flagSchemeMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Mat" => Matrix (Fin (n + n)) (Fin (n + n)) ℝ
local notation "ρ" => bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
local notation "r" => generalLinearRealPointHom (G).X.left (n + n) (ρ)
local notation "Reindex" => Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv.symm : Fin (n + n) ≃ Ax)

private local instance flagAmbientPointTopology (k : ℕ) :
    TopologicalSpace (points ℝ (symplecticGroupScheme ℝ k).X.left ℝ) :=
  realPointsTopology (symplecticGroupScheme ℝ k).X.left

private local instance flagAmbientPointCharts (k : ℕ) :
    ChartedSpace (Model (symplecticGroupScheme ℝ k)) (points ℝ (symplecticGroupScheme ℝ k).X.left ℝ) :=
  realPointsChartedSpace (symplecticGroupScheme ℝ k).X.left

private local instance flagAmbientPointLieGroup (k : ℕ) :
    LieGroup (Chart (symplecticGroupScheme ℝ k)) ∞ (points ℝ (symplecticGroupScheme ℝ k).X.left ℝ) :=
  realPoints_lieGroup (symplecticGroupScheme ℝ k).X.left

private local instance flagAmbientPointT2 (k : ℕ) :
    T2Space (points ℝ (symplecticGroupScheme ℝ k).X.left ℝ) :=
  realPoints_t2Space (symplecticGroupScheme ℝ k).X.left

variable (n) in
theorem realSymplecticDefiningMatrix_smooth :
    ContMDiff (Chart G) 𝓘(ℝ, Mat) ∞ (r) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom (r)
    (continuous_generalLinearRealPointHom (G).X.left (n + n) (ρ))

variable (n) in
private def realSymplecticDefiningDifferential : Tangent G →ₗ⁅ℝ⁆ Mat :=
  (LieGroups.unitsLieAlgebraEquiv (A := Mat)).toLieHom.comp
    (LieGroups.homLieHom (r) (realSymplecticDefiningMatrix_smooth n))

variable (n) in
private theorem realSymplecticDefiningDifferential_matrix (v : Tangent G) :
    (Reindex) (realSymplecticDefiningDifferential n v) = (realSymplecticTangentMatrixEquiv n v).val := by
  have hd := generalLinear_differential_eq_dualNumber_snd (G).X.left (ρ)
    (realSymplecticDefiningMatrix_smooth n) v
  let p := (realPointTangent (G).X.left (1 : pt ⟶ (G).X) v).val
  ext i k
  change LieGroups.unitsLieAlgebraEquiv (A := Mat)
    (LieGroups.homLieHom (r) (realSymplecticDefiningMatrix_smooth n) v)
      (finSumFinEquiv i) (finSumFinEquiv k) =
        ((symplecticMatrixPointEquiv ℝ (DualNumber ℝ) n p).val i k).snd
  rw [hd]
  exact congrArg TrivSqZeroExt.snd (symplecticDefiningPoint_entry p i k)

variable (n) in
/-- The tangent of the actual real symplectic group is identified as a
Lie algebra with its defining infinitesimal matrices. -/
def realSymplecticDefiningLieEquiv : Tangent G ≃ₗ⁅ℝ⁆ spR := by
  let F := (Reindex).toLieEquiv.toLieHom.comp (realSymplecticDefiningDifferential n)
  let E := realSymplecticTangentMatrixEquiv n
  have he (v : Tangent G) : F v = (E v).val := realSymplecticDefiningDifferential_matrix n v
  refine { E with map_add' := ?_, map_smul' := ?_, map_lie' := ?_ }
  · intro X Y
    apply Subtype.ext
    change (E (X + Y)).val = (E X).val + (E Y).val
    rw [← he, ← he, ← he, map_add]
  · intro a X
    apply Subtype.ext
    change (E (a • X)).val = a • (E X).val
    rw [← he, ← he, map_smul]
  · intro X Y
    apply Subtype.ext
    change (E ⁅X, Y⁆).val = ⁅(E X).val, (E Y).val⁆
    rw [← he, ← he, ← he]
    exact F.map_lie X Y

variable (n) in
theorem realSymplecticDefiningLieEquiv_apply (X : Tangent G) :
    realSymplecticDefiningLieEquiv n X = realSymplecticTangentMatrixEquiv n X := rfl

variable (n) in
/-- The defining representation is faithful on the analytic Lie algebra. -/
theorem realSymplecticDefiningMatrix_differential_injective :
    Function.Injective (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, Mat)) (r)) := by
  intro X Y h
  apply (realSymplecticDefiningLieEquiv n).injective
  apply Subtype.ext
  change (realSymplecticTangentMatrixEquiv n X).val = (realSymplecticTangentMatrixEquiv n Y).val
  rw [← realSymplecticDefiningDifferential_matrix, ← realSymplecticDefiningDifferential_matrix]
  exact congrArg (fun Z ↦ (Reindex) (LieGroups.unitsLieAlgebraEquiv (A := Mat) Z)) h

variable (n) in
/-- The Lie-group exponential has the matrix exponential as its defining
matrix under the actual infinitesimal symplectic representation. -/
theorem realSymplecticDefiningExp_matrix (X : Tangent G) :
    (symplecticMatrixPointEquiv ℝ ℝ n (show pt ⟶ (G).X from lieGroupExp (I := Chart G) X)).val =
      NormedSpace.exp (realSymplecticDefiningLieEquiv n X).val := by
  let p : pt ⟶ (G).X := lieGroupExp (I := Chart G) X
  have hp : (symplecticMatrixPointEquiv ℝ ℝ n p).val = (Reindex) ((r) p).val := by
    ext i k
    exact (symplecticDefiningPoint_entry p i k).symm
  have h := lieGroupExp_naturality (r) (realSymplecticDefiningMatrix_smooth n) X
  change (r) p = lieGroupExp (I := 𝓘(ℝ, Mat))
    (LieGroups.homLieHom (r) (realSymplecticDefiningMatrix_smooth n) X) at h
  rw [hp, h, units_val_lieGroupExp]
  change (Reindex) (NormedSpace.exp (realSymplecticDefiningDifferential n X)) = _
  rw [NormedSpace.map_exp (Reindex) (Reindex).toLinearMap.toContinuousLinearMap.continuous,
    realSymplecticDefiningDifferential_matrix, realSymplecticDefiningLieEquiv_apply]


variable (n) in
/-- The analytic adjoint of a real symplectic point is conjugation by its
defining matrix on the defining infinitesimal matrices. -/
theorem realSymplecticDefiningLieEquiv_adjoint
    (g : pt ⟶ (G).X) (X : Tangent G) :
    (realSymplecticDefiningLieEquiv n (LieGroups.lieAdjoint (I := Chart G) g X)).val =
      (symplecticMatrixPointEquiv ℝ ℝ n g).val *
      (realSymplecticDefiningLieEquiv n X).val * (symplecticMatrixPointEquiv ℝ ℝ n g⁻¹).val := by
  have hM (z : pt ⟶ (G).X) :
      (symplecticMatrixPointEquiv ℝ ℝ n z).val = (Reindex) ((r) z).val := by
    apply Matrix.ext
    intro i k
    exact (symplecticDefiningPoint_entry z i k).symm
  have hD (Y : Tangent G) :
      (Reindex) (realSymplecticDefiningDifferential n Y) = (realSymplecticDefiningLieEquiv n Y).val :=
    realSymplecticDefiningDifferential_matrix n Y
  rw [← hD, ← hD]
  change (Reindex) (LieGroups.unitsLieAlgebraEquiv
    (LieGroups.homLieDifferential (I := Chart G) (J := 𝓘(ℝ, Mat)) (r)
      (LieGroups.lieAdjoint (I := Chart G) g X))) = _
  rw [LieGroups.homLieDifferential_adjoint (r) (realSymplecticDefiningMatrix_smooth n),
    unitsLieAlgebraEquiv_lieAdjoint, map_mul, map_mul, ← hM, ← map_inv (r), ← hM]
  rfl


/-- The real Lie algebra of the smooth parabolic scheme. -/
def SplitFlagSmoothScheme.RealParabolicLie := Tangent (S.parabolic : Grp (Over Base))

instance : LieRing S.RealParabolicLie := inferInstanceAs (LieRing (Tangent (S.parabolic : Grp (Over Base))))

instance : LieAlgebra ℝ S.RealParabolicLie :=
  inferInstanceAs (LieAlgebra ℝ (Tangent (S.parabolic : Grp (Over Base))))

/-- Exponential in the smooth real points of the flag parabolic. -/
def SplitFlagSmoothScheme.parabolicRealExp (X : S.RealParabolicLie) :
    pt ⟶ (S.parabolic : Grp (Over Base)).X :=
  lieGroupExp (I := Chart (S.parabolic : Grp (Over Base))) X

theorem SplitFlagSmoothScheme.parabolicRealExp_zero : S.parabolicRealExp 0 = 1 :=
  lieGroupExp_zero

/-- The corresponding Lie algebra isomorphism for the real flag
parabolic is induced by the differential of its inclusion. -/
def SplitFlagSmoothScheme.parabolicRealLieEquiv :
    S.RealParabolicLie ≃ₗ⁅ℝ⁆ lemma47SplitParabolicMatrixLie (S := ℝ) c := by
  let Q : Grp (Over Base) := S.parabolic
  let i := realGroupHom S.parabolic.arrow
  have hi : ContMDiff (Chart Q) (Chart G) ∞ i := realGroupHom_smooth S.parabolic.arrow
  let D := LieGroups.homLieHom i hi
  let A := realSymplecticDefiningLieEquiv n
  let F := A.toLieHom.comp D
  let P := lemma47SplitParabolicMatrixLie (S := ℝ) c
  have hF (X : Tangent Q) : F X ∈ P := (S.realTangent_mem_iff (D X)).mp ⟨X, rfl⟩
  let f : Tangent Q →ₗ⁅ℝ⁆ P :=
    { toLinearMap := F.toLinearMap.codRestrict P.toSubmodule hF
      map_lie' := fun {X Y} ↦ Subtype.ext (F.map_lie X Y) }
  apply LieEquiv.ofBijective f
  constructor
  · have h₁ : Function.Injective i := subgroupSchemePoints_injective G S.parabolic pt
    let : Finite i.ker := by rw [i.ker_eq_bot h₁]; infer_instance
    have hD : Function.Injective D := injective_mfderiv_of_finite_ker i hi
    exact fun X Y h ↦ hD (A.injective (congrArg Subtype.val h))
  · intro X
    have hX : A (A.symm X.val) ∈ P := (A.apply_symm_apply X.val).symm ▸ X.property
    obtain ⟨v, hv⟩ := (S.realTangent_mem_iff (A.symm X.val)).mpr hX
    exact ⟨v, Subtype.ext ((congrArg A hv).trans (A.apply_symm_apply X.val))⟩

/-- In ambient defining coordinates the isomorphism is the differential
of the actual parabolic inclusion. -/
theorem SplitFlagSmoothScheme.parabolicRealLieEquiv_apply
    (X : S.RealParabolicLie) :
    (S.parabolicRealLieEquiv X).val = realSymplecticDefiningLieEquiv n
      (LieGroups.homLieDifferential (I := Chart (S.parabolic : Grp (Over Base))) (J := Chart G)
        (realGroupHom S.parabolic.arrow) X) := rfl

/-- The real parabolic exponential has the matrix exponential in the signed
flag coordinates, with tangent given by the Lie algebra comparison. -/
theorem SplitFlagSmoothScheme.parabolicRealExp_matrix
    (X : S.RealParabolicLie) :
    (S.parabolicRealEquiv (S.parabolicRealExp X)).val.val =
      NormedSpace.exp (S.parabolicRealLieEquiv X).val.val := by
  let i := realGroupHom S.parabolic.arrow
  change (symplecticMatrixPointEquiv ℝ ℝ n (i (lieGroupExp (I := Chart (S.parabolic : Grp (Over Base))) X))).val = _
  rw [lieGroupExp_naturality i (realGroupHom_smooth S.parabolic.arrow), realSymplecticDefiningExp_matrix,
    S.parabolicRealLieEquiv_apply]
  rfl

end ClassicalFPP.SectionFour
