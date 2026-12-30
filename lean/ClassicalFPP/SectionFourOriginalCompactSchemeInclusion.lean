import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import ClassicalFPP.SectionFourSplitFlagSchemeTangent
import ClassicalFPP.SectionFourOriginalCompactTangentComparison
import ClassicalFPP.SectionFourOriginalRealCompactAdjoint

/-! The original compact group as a smooth closed subgroup of the symplectic group. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Scheme WithConv TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable (n : ℕ)

local notation "H" => GeneralLinear.coordinateHopfAlgebra ℝ (n + n)
local notation "SpIdeal" => bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "SpG" => symplecticGroupScheme ℝ n

/-- The original compact group scheme is defined by preserving the
symplectic form and the real Euclidean form. -/
abbrev originalSymplecticCompactScheme : Grp (Over Base) :=
  TauCeti.CommHopfAlgCat.quotientSpec H (compactSymplecticHopfIdeal n)

local notation "K" => originalSymplecticCompactScheme n

/-- The original compact subgroup scheme inclusion is induced by
adding the Euclidean form equations to the symplectic form equations. -/
def originalSymplecticCompactInclusion : K ⟶ SpG :=
  TauCeti.CommHopfAlgCat.quotientSpecMapOfLe H
    (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)

instance : IsClosedImmersion (originalSymplecticCompactInclusion n).hom.hom.left :=
  TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecMapOfLe H
    (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)

private local instance compactCoordinateSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n)

private local instance : Smooth (K).X.hom := compactCoordinateSmooth n

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n

private theorem coordinateRestriction_matrix (f : A₀ →ₐ[ℝ] ℝ) :
    (symplecticGenericBlockMatrix ℝ n).map
      (f.comp (CommHopfAlgCat.quotientMapOfLe H
        (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)).hom.toAlgHom) =
      (compactSymplecticGenericMatrix n).map f := by
  ext i j
  change f ((CommHopfAlgCat.quotientMapOfLe H
    (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)).hom
      ((CommHopfAlgCat.mkQuotient H SpIdeal).hom (GeneralLinear.genericMatrix ℝ (n + n)
        (finSumFinEquiv i) (finSumFinEquiv j)))) = _
  exact congrArg f (CommHopfAlgCat.quotientMapOfLe_mk H
    (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)
    (GeneralLinear.genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j)))

/-- The smooth scheme inclusion acts on real points by the original
real defining matrix of the compact Cartan pair. -/
theorem originalSymplecticCompactInclusion_matrix (k : pt ⟶ (K).X) :
    (symplecticMatrixPointEquiv ℝ ℝ n (realGroupHom (originalSymplecticCompactInclusion n) k)).val =
      originalRealCompactPointMatrix n k := by
  let p := (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm k
  let q := CommHopfAlgCat.quotientMapOfLe H (le_sup_left : SpIdeal ≤ compactSymplecticHopfIdeal n)
  have h : (Spec.mapMulEquiv (BialgHom.mapDomain q.hom p) : pt ⟶ (SpG).X) =
      realGroupHom (originalSymplecticCompactInclusion n) k := by
    calc
      _ = Spec.mapMulEquiv p ≫ (originalSymplecticCompactInclusion n).hom.hom :=
        TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain (.of ℝ ℝ) q.hom p
      _ = _ := congrArg (fun y : pt ⟶ (K).X ↦
        y ≫ (originalSymplecticCompactInclusion n).hom.hom)
          ((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).apply_symm_apply k)
  rw [← h]
  change (symplecticGenericBlockMatrix ℝ n).map
    ((Spec.mapMulEquiv (R := ℝ) (S := symplecticCoordinateAlgebra ℝ n) (T := ℝ)).symm
      (Spec.mapMulEquiv (BialgHom.mapDomain q.hom p))).ofConv = _
  rw [MulEquiv.symm_apply_apply]
  exact coordinateRestriction_matrix n p.ofConv

/-- The inclusion realizes the original compact points inside the
orthogonal subgroup of the real symplectic group. -/
theorem originalSymplecticCompactInclusion_orthogonal (k : pt ⟶ (K).X) :
    let A := (symplecticMatrixPointEquiv ℝ ℝ n (realGroupHom (originalSymplecticCompactInclusion n) k)).val
    A.transpose * A = 1 := by
  dsimp only
  rw [originalSymplecticCompactInclusion_matrix]
  let p := ((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm k).ofConv
  have h := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A₀ ↦ M.map p)
    (compactSymplecticGenericMatrix_orthogonal n)
  simpa only [originalRealCompactPointMatrix, p, Matrix.transpose_map, Matrix.map_mul,
    Matrix.map_one _ (map_zero p) (map_one p)] using h

/-- Every orthogonal real symplectic matrix is the image of an original
compact point under the closed scheme inclusion. -/
theorem originalSymplecticCompactInclusion_range_iff (z : pt ⟶ (SpG).X) :
    z ∈ (realGroupHom (originalSymplecticCompactInclusion n)).range ↔
    (symplecticMatrixPointEquiv ℝ ℝ n z).val.transpose *
      (symplecticMatrixPointEquiv ℝ ℝ n z).val = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact originalSymplecticCompactInclusion_orthogonal n k
  · intro h
    let M := symplecticMatrixPointEquiv ℝ ℝ n z
    let p := compactCoordinateEval n M.val M.property h
    let e := Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)
    let k := e (toConv p)
    refine ⟨k, (symplecticMatrixPointEquiv ℝ ℝ n).injective (Subtype.ext ?_)⟩
    rw [originalSymplecticCompactInclusion_matrix]
    change (compactSymplecticGenericMatrix n).map (e.symm (e (toConv p))).ofConv = M.val
    rw [e.symm_apply_apply]
    exact compactCoordinateEval_matrix n M.val M.property h


/-- Under the defining infinitesimal identification, the analytic adjoint
action of the actual compact subgroup equals the rational adjoint action. -/
theorem originalSymplecticCompactInclusion_adjoint
    (k : pt ⟶ (K).X) (Y : ℂ ⊗[ℝ] GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) :
    complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
      (complexifiedGroupAdjoint (I := Chart SpG) (realGroupHom (originalSymplecticCompactInclusion n)) k Y) =
      ClassicalFPP.RationalComodule.atPoint (CompactRealPoints.pointHom A₀ k).ofConv
        (compactOriginalAdjoint n)
        (complexificationLieEquiv (realSymplecticDefiningLieEquiv n) Y) := by
  let E := realSymplecticDefiningLieEquiv n
  let F := complexificationLieEquiv E
  let i := realGroupHom (originalSymplecticCompactInclusion n)
  let M := symplecticMatrixPointEquiv ℝ ℝ n
  apply symplecticComplexification.injective
  apply Subtype.ext
  change (symplecticComplexification (F (complexifiedGroupAdjoint (I := Chart SpG) i k Y))).val =
    (symplecticComplexification (ClassicalFPP.RationalComodule.atPoint
      (CompactRealPoints.pointHom A₀ k).ofConv (compactOriginalAdjoint n) (F Y))).val
  rw [compactOriginalAdjoint_realPoint]
  have hk : originalRealCompactPointMatrix n k = (M (i k)).val :=
    (originalSymplecticCompactInclusion_matrix n k).symm
  have hki : (compactSymplecticGenericMatrix n).map
      (((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm k)⁻¹).ofConv =
      (M ((i k)⁻¹)).val := by
    let χ : (pt ⟶ (K).X) ≃* WithConv (A₀ →ₐ[ℝ] ℝ) :=
      (Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm
    change (compactSymplecticGenericMatrix n).map ((χ k)⁻¹).ofConv = (M ((i k)⁻¹)).val
    rw [← map_inv χ k, ← map_inv i k]
    exact (originalSymplecticCompactInclusion_matrix n (k⁻¹ : pt ⟶ (K).X)).symm
  rw [hk, hki]
  induction Y using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero (complexifiedGroupAdjoint (I := Chart SpG) i k)]
    simp
  | add Y Z hY hZ =>
    have hc (U V : LieAlgebra.Symplectic.sp (Fin n) ℂ) :
        (U + V).val = U.val + V.val := rfl
    simp only [map_add, hc, Matrix.mul_add, Matrix.add_mul, hY, hZ]
  | tmul t Y =>
    rw [complexifiedGroupAdjoint_tmul]
    dsimp only [F]
    rw [complexificationLieEquiv_tmul, complexificationLieEquiv_tmul,
      symplecticComplexification_tmul, symplecticComplexification_tmul]
    change t • (E (LieGroups.lieAdjoint (I := Chart SpG) (i k) Y)).val.map Complex.ofRealHom =
      (M (i k)).val.map Complex.ofRealHom * (t • (E Y).val.map Complex.ofRealHom) *
        (M ((i k)⁻¹)).val.map Complex.ofRealHom
    rw [realSymplecticDefiningLieEquiv_adjoint, Matrix.map_mul, Matrix.map_mul,
      Matrix.mul_smul, Matrix.smul_mul]


end ClassicalFPP.SectionFour
