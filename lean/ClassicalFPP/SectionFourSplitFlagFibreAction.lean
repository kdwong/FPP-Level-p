import ClassicalFPP.SectionFourSplitFlagRadicalTangent
import ClassicalFPP.SectionFourTrivialParabolicComparison
import ClassicalFPP.SectionFourLemma47PlanePair
import ClassicalFPP.SectionFourLemma47ResidualPair
import ClassicalFPP.SectionFourPlaneDiscreteSeriesUntwistedIdentification

/-! The analytic and algebraic actions on the positive plane factors of the split Levi. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix LieAlgebra Scheme
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open ClassicalFPP.MatrixNormalization
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)
  {a : ℝ} {A : Type*} [Fintype A] [DecidableEq A] (b : A ≃ lemma47SplitFibre c a)

local notation "Ax" => Fin n ⊕ Fin n
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "P" => (S.parabolic : Grp (Over Base))
local notation "L" => ↥(symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c))
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
local notation "ι" => (fun u : A ↦ (b u).val)
local notation "Mat" => Matrix A A ℝ
local notation "JM" => 𝓘(ℝ, Mat)

private def flagLeviFibreMatrixHom : L →* Mat := by
  classical
  refine { toFun := fun g ↦ g.val.val.submatrix ι ι, map_one' := ?_, map_mul' := ?_ }
  · exact Matrix.submatrix_one _ (Subtype.val_injective.comp b.injective)
  · intro g h
    have hg : ∀ u v, w u ≠ w v → g.val.val u v = 0 :=
      (commute_realDiagonal_iff_support w _).mp
        ((mem_symplecticSplitFlagLevi_iff_commute c g.val).mp g.property)
    change (g.val.val * h.val.val).submatrix ι ι = _
    have hh := congrArg (Matrix.reindexAlgEquiv ℝ ℝ b.symm)
      (splitFibre_submatrix_mul w a g.val.val h.val.val hg)
    rw [map_mul] at hh
    exact hh

/-- Projection from the actual real parabolic to the general linear group
of a split eigenspace in the coordinates specified by the given equivalence. -/
def SplitFlagSmoothScheme.fibreRealProjection :
    (pt ⟶ (P).X) →* Matrix.GeneralLinearGroup A ℝ :=
  ((flagLeviFibreMatrixHom b).toHomUnits.comp S.leviRealEquiv.toMonoidHom).comp
    (realGroupHom S.retraction)

theorem SplitFlagSmoothScheme.fibreRealProjection_matrix (p : pt ⟶ (P).X) :
    (S.fibreRealProjection b p).val = (S.parabolicRealEquiv p).val.val.submatrix ι ι := by
  apply Matrix.ext
  intro u v
  change (S.leviRealEquiv (realGroupHom S.retraction p)).val.val (ι u) (ι v) = _
  rw [S.retraction_real_apply, splitFlagLeviRetraction_apply,
    if_pos ((b u).property.trans (b v).property.symm)]
  rfl

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

private local instance fibrePointGroup (Q : Grp (Over Base)) :
    GrpObj (Q.X.left.asOver Base) := Q.grp

private local instance fibrePointTopology (Q : Grp (Over Base)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left

private local instance fibrePointSmooth (Q : Grp (Over Base)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Base) := inferInstanceAs (Smooth Q.X.hom)

private local instance fibrePointCharts (Q : Grp (Over Base)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left

private local instance fibrePointLieGroup (Q : Grp (Over Base)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left

private local instance fibrePointT2 (Q : Grp (Over Base)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left

private local instance fibreMatrixComplete (A : Type*) [Fintype A] :
    CompleteSpace (Matrix A A ℝ) := FiniteDimensional.complete ℝ _

private local instance fibreMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance fibreParabolicAffine : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (P).X.hom := S.parabolic_smooth

/-- Projection to the general linear factor is smooth for the actual
parabolic manifold structure. -/
theorem SplitFlagSmoothScheme.fibreRealProjection_smooth :
    ContMDiff (Chart P) JM ∞ (S.fibreRealProjection b) := by
  let : TopologicalSpace (points ℝ (SpG).X.left ℝ) := realPointsTopology (SpG).X.left
  let : ChartedSpace (Model SpG) (points ℝ (SpG).X.left ℝ) := realPointsChartedSpace (SpG).X.left
  let : LieGroup (Chart SpG) ∞ (points ℝ (SpG).X.left ℝ) := realPoints_lieGroup (SpG).X.left
  let : T2Space (points ℝ (SpG).X.left ℝ) := realPoints_t2Space (SpG).X.left
  let ρ := bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
  let R := generalLinearRealPointHom (SpG).X.left (n + n) ρ
  let M := Matrix (Fin (n + n)) (Fin (n + n)) ℝ
  let j : A → Fin (n + n) := fun u ↦ finSumFinEquiv (ι u)
  let F : M →ₗ[ℝ] Mat :=
    { toFun := fun X ↦ X.submatrix j j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hR : ContMDiff (Chart SpG) 𝓘(ℝ, M) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom (SpG).X.left (n + n) ρ)
  have hf : Units.val ∘ S.fibreRealProjection b =
      fun p ↦ F (R (realGroupHom S.parabolic.arrow p)).val := by
    funext p
    rw [Function.comp_apply, S.fibreRealProjection_matrix]
    apply Matrix.ext
    intro u v
    exact (symplecticDefiningPoint_entry (realGroupHom S.parabolic.arrow p) (ι u) (ι v)).symm
  rw [hf]
  exact F.toContinuousLinearMap.contMDiff.comp (Units.contMDiff_val.comp
    (hR.comp (realGroupHom_smooth S.parabolic.arrow)))

/-- The analytic differential of a split fibre projection is the
restriction of the defining infinitesimal matrix to that eigenspace. -/
theorem SplitFlagSmoothScheme.fibreRealProjection_differential (X : S.RealParabolicLie) :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Chart P) (J := JM) (S.fibreRealProjection b) X) =
      (S.parabolicRealLieEquiv X).val.val.submatrix ι ι := by
  let q := S.fibreRealProjection b
  let M := Matrix Ax Ax ℝ
  let B := (S.parabolicRealLieEquiv X).val.val
  let D := LieGroups.unitsLieAlgebraEquiv
    (LieGroups.homLieDifferential (I := Chart P) (J := JM) q X)
  let F : M →ₗ[ℝ] Mat :=
    { toFun := fun Y ↦ Y.submatrix ι ι
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h (t : ℝ) : (q (S.parabolicRealExp (t • X))).val = NormedSpace.exp (t • D) := by
    change (q (lieGroupExp (I := Chart P) (t • X))).val = _
    rw [lieGroupExp_naturality q (S.fibreRealProjection_smooth b), units_val_lieGroupExp, map_smul, map_smul]
    rfl
  have h' (t : ℝ) : (q (S.parabolicRealExp (t • X))).val = F (NormedSpace.exp (t • B)) := by
    change (S.fibreRealProjection b (S.parabolicRealExp (t • X))).val = _
    rw [S.fibreRealProjection_matrix, S.parabolicRealExp_matrix, map_smul]
    rfl
  have hD : HasDerivAt (fun t : ℝ ↦ (q (S.parabolicRealExp (t • X))).val) D 0 := by
    simp_rw [h]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const D (0 : ℝ)
  have hB : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • B)) B 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const B (0 : ℝ)
  have hF : HasDerivAt (fun t : ℝ ↦ (q (S.parabolicRealExp (t • X))).val) (F B) 0 := by
    simp_rw [h']
    exact F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hB
  exact hD.unique hF


/-- On each split eigenspace, the complexified differential of the actual
real factor projection is the algebraic Levi action in the same coordinates. -/
theorem SplitFlagSmoothScheme.fibreRealProjection_complex_differential (X : S.RealParabolicLie) :
    generalLinearMatrixLieEquiv (I := A)
      ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart P) (J := JM)
        (S.fibreRealProjection b) X) =
      Matrix.reindex b.symm b.symm (lemma47SplitFibreLieHom c a
        (lemma47OriginalSplitLeviProjection n c
          (lemma47SplitRealParabolicTangent c (S.parabolicRealLieEquiv X)))) := by
  rw [generalLinearMatrixLieEquiv_tmul, one_smul, S.fibreRealProjection_differential b]
  apply Matrix.ext
  intro u v
  change ((S.parabolicRealLieEquiv X).val.val (ι u) (ι v) : ℂ) =
    (symplecticComplexification (lemma47OriginalSplitLeviProjection n c
      (lemma47SplitRealParabolicTangent c (S.parabolicRealLieEquiv X))).val).val (ι u) (ι v)
  rw [lemma47SplitRealParabolicTangent_projection, symplecticComplexification_tmul, one_smul]
  change (_ : ℂ) =
    algebraMap ℝ ℂ (if w (ι u) = w (ι v) then (S.parabolicRealLieEquiv X).val.val (ι u) (ι v) else 0)
  rw [if_pos ((b u).property.trans (b v).property.symm)]
  rfl


section Residual

variable {m : ℕ} {Z D : Type} [Fintype Z] [DecidableEq Z]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j)
  (f : Z ≃ Fin m) (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "axis" => lemma47SplitAxis I e d
local notation "zeroFibre" => (Equiv.sumCongr f f).symm.trans (lemma47ZeroSplitFibreEquiv I e d hd)
local notation "P′" => (T.parabolic : Grp (Over Base))
local notation "J₀" => 𝓘(ℝ, Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)

/-- The differential of the actual zero-eigenspace projection, in its
defining general linear representation, is the algebraic residual
symplectic projection. -/
theorem lemma47SplitResidualOriginalLieProjection_real_matrix (X : T.RealParabolicLie) :
    let Y := lemma47OriginalSplitLeviProjection n axis
      (lemma47SplitRealParabolicTangent axis (T.parabolicRealLieEquiv X))
    generalLinearMatrixLieEquiv (I := Fin m ⊕ Fin m)
      ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart P′) (J := J₀)
        (T.fibreRealProjection zeroFibre) X) =
      (symplecticComplexification (lemma47SplitResidualOriginalLieProjection I e d hd f Y)).val := by
  intro Y
  rw [T.fibreRealProjection_complex_differential zeroFibre X]
  change _ = (symplecticComplexification
    (symplecticComplexification.symm _)).val
  rw [LieEquiv.apply_symm_apply]
  rfl


variable [Fintype D] [DecidableEq D] (he : Function.Injective d)

local notation "G₀" => symplecticGroupScheme ℝ m

/-- The projection from the real parabolic onto the original residual
symplectic group is the zero block of the split Levi product. -/
def SplitFlagSmoothScheme.residualRealProjection :
    (pt ⟶ (P′).X) →* (pt ⟶ (G₀).X) :=
  let E := (lemma47SplitLeviEquiv (S := ℝ) I d hd he).trans (realSplitFlagLevi_reindex I e d)
  let l := T.leviRealEquiv.toMonoidHom.comp (realGroupHom T.retraction)
  (symplecticMatrixPointEquiv ℝ ℝ m).symm.toMonoidHom.comp
    ((symplecticReindex (S := ℝ) f).toMonoidHom.comp
      ((MonoidHom.fst (Matrix.symplecticGroup Z ℝ) _).comp (E.symm.toMonoidHom.comp l)))

/-- In the defining representation, the residual symplectic projection
is the same matrix as the general linear projection to the zero eigenspace. -/
theorem SplitFlagSmoothScheme.residualRealProjection_matrix (p : pt ⟶ (P′).X) :
    (symplecticMatrixPointEquiv ℝ ℝ m (T.residualRealProjection I e d hd f he p)).val =
      (T.fibreRealProjection zeroFibre p).val := by
  let E := (lemma47SplitLeviEquiv (S := ℝ) I d hd he).trans (realSplitFlagLevi_reindex I e d)
  let l := T.leviRealEquiv (realGroupHom T.retraction p)
  let A := E.symm l
  let R := SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma I) ℝ
  let C := symplecticCoordinateReindex (S := ℝ) e
  have h := lemma47SplitLeviEquiv_matrix I d hd he A.1 A.2
  have hA : E A = l := E.apply_symm_apply l
  have hC : (lemma47SplitLeviEquiv (S := ℝ) I d hd he A).val.val = C.symm l.val.val := by
    apply C.injective
    rw [C.apply_symm_apply]
    exact congrArg (fun x : ↥(symplecticSplitFlagParabolic axis ⊓
      symplecticSplitFlagParabolic (-axis)) ↦ x.val.val) hA
  change R ((lemma47SplitLeviEquiv (S := ℝ) I d hd he A).val.val) = _ at h
  rw [hC] at h
  have hm := congrArg Matrix.toBlocks₁₁ h
  rw [Matrix.toBlocks_fromBlocks₁₁] at hm
  change (symplecticMatrixPointEquiv ℝ ℝ m
    ((symplecticMatrixPointEquiv ℝ ℝ m).symm (symplecticReindex (S := ℝ) f A.1))).val = _
  rw [MulEquiv.apply_symm_apply, T.fibreRealProjection_matrix]
  change symplecticCoordinateReindex f A.1.val = _
  rw [← hm]
  have hl (u v : Fin m ⊕ Fin m) :
      l.val.val ((zeroFibre) u).val ((zeroFibre) v).val =
        (T.parabolicRealEquiv p).val.val ((zeroFibre) u).val ((zeroFibre) v).val := by
    change (T.leviRealEquiv (realGroupHom T.retraction p)).val.val
        ((zeroFibre) u).val ((zeroFibre) v).val = _
    rw [T.retraction_real_apply, splitFlagLeviRetraction_apply,
      if_pos (((zeroFibre) u).property.trans ((zeroFibre) v).property.symm)]
  apply Matrix.ext
  rintro (u | u) (v | v)
  · exact hl (.inl u) (.inl v)
  · exact hl (.inl u) (.inr v)
  · exact hl (.inr u) (.inl v)
  · exact hl (.inr u) (.inr v)

private local instance residualDefiningClosed :
    IsClosedImmersion (bilinearStabilizerInclusion (symplecticFormMatrix ℝ m)).hom.hom.left :=
  TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ (m + m))
    (bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ m))

/-- The projection to the actual residual symplectic group is smooth. -/
theorem SplitFlagSmoothScheme.residualRealProjection_smooth :
    ContMDiff (Chart P′) (Chart G₀) ∞ (T.residualRealProjection I e d hd f he) := by
  let : TopologicalSpace (points ℝ (G₀).X.left ℝ) := realPointsTopology (G₀).X.left
  let M := Matrix (Fin (m + m)) (Fin (m + m)) ℝ
  let R := generalLinearRealPointHom (G₀).X.left (m + m)
    (bilinearStabilizerInclusion (symplecticFormMatrix ℝ m))
  let F := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))
  let q := T.residualRealProjection I e d hd f he
  let u := T.fibreRealProjection zeroFibre
  have hR : Topology.IsEmbedding R :=
    (isClosedEmbedding_generalLinearRealPointHom (G₀).X.left (m + m)
      (bilinearStabilizerInclusion (symplecticFormMatrix ℝ m))).isEmbedding
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom q
  apply hR.continuous_iff.mpr
  apply (Units.isOpenEmbedding_val (R := M)).isEmbedding.continuous_iff.mpr
  have h : Units.val ∘ R ∘ q = fun p ↦ F (u p).val := by
    funext p
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).surjective j
    have hd' := symplecticDefiningPoint_entry (q p) i j
    rw [T.residualRealProjection_matrix I e d hd f he p] at hd'
    exact hd'.trans (by
      change (u p).val i j =
        (u p).val (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  rw [h]
  exact F.toLinearMap.toContinuousLinearMap.continuous.comp
    (Units.continuous_val.comp (T.fibreRealProjection_smooth zeroFibre).continuous)

/-- The analytic differential of projection to the residual symplectic group
agrees, after complexification, with the original algebraic Levi projection. -/
theorem lemma47SplitResidualOriginalLieProjection_real (X : T.RealParabolicLie) :
    let Y := lemma47OriginalSplitLeviProjection n axis
      (lemma47SplitRealParabolicTangent axis (T.parabolicRealLieEquiv X))
    let D := LieGroups.homLieDifferential (I := Chart P′) (J := Chart G₀)
      (T.residualRealProjection I e d hd f he) X
    (1 : ℂ) ⊗ₜ[ℝ] realSymplecticDefiningLieEquiv m D =
      lemma47SplitResidualOriginalLieProjection I e d hd f Y := by
  intro Y D
  let q := T.residualRealProjection I e d hd f he
  let u := T.fibreRealProjection zeroFibre
  let E := LieGroups.homLieDifferential (I := Chart P′) (J := J₀) u X
  let A := (realSymplecticDefiningLieEquiv m D).val
  let B := LieGroups.unitsLieAlgebraEquiv E
  have h (t : ℝ) : NormedSpace.exp (t • A) = NormedSpace.exp (t • B) := by
    calc
      _ = (symplecticMatrixPointEquiv ℝ ℝ m (q (T.parabolicRealExp (t • X)))).val := by
        symm
        change (symplecticMatrixPointEquiv ℝ ℝ m (q (lieGroupExp (I := Chart P′) (t • X)))).val = _
        rw [lieGroupExp_naturality q (T.residualRealProjection_smooth I e d hd f he),
          map_smul, realSymplecticDefiningExp_matrix, map_smul]
        rfl
      _ = (u (T.parabolicRealExp (t • X))).val :=
        T.residualRealProjection_matrix I e d hd f he _
      _ = _ := by
        change (u (lieGroupExp (I := Chart P′) (t • X))).val = _
        rw [lieGroupExp_naturality u (T.fibreRealProjection_smooth zeroFibre),
          units_val_lieGroupExp, map_smul, map_smul]
        rfl
  have hA : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hB : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) B 0 := by
    simp_rw [h]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const B (0 : ℝ)
  apply symplecticComplexification.injective
  apply Subtype.ext
  change (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] realSymplecticDefiningLieEquiv m D)).val =
    (symplecticComplexification (lemma47SplitResidualOriginalLieProjection I e d hd f Y)).val
  have hmatrix := lemma47SplitResidualOriginalLieProjection_real_matrix I e d hd f T X
  change generalLinearMatrixLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] E) =
    (symplecticComplexification (lemma47SplitResidualOriginalLieProjection I e d hd f Y)).val at hmatrix
  rw [symplecticComplexification_tmul, one_smul, ← hmatrix, generalLinearMatrixLieEquiv_tmul, one_smul]
  exact congrArg (fun M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
    M.map Complex.ofRealHom) (hA.unique hB)

private local instance residualKilling : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp

/-- On every real parabolic tangent the inflated residual coefficient acts
through the differential of the actual residual symplectic projection. -/
theorem lemma47SplitResidualModule_real_action
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates) (X : T.RealParabolicLie) :
    let Y := lemma47OriginalSplitLeviProjection n axis
      (lemma47SplitRealParabolicTangent axis (T.parabolicRealLieEquiv X))
    let D := LieGroups.homLieDifferential (I := Chart P′) (J := Chart G₀)
      (T.residualRealProjection I e d hd f he) X
    (lemma47SplitResidualModule I e d hd he f H).action Y =
      H.action ((1 : ℂ) ⊗ₜ[ℝ] realSymplecticDefiningLieEquiv m D) := by
  intro Y D
  rw [lemma47SplitResidualOriginalLieProjection_real I e d hd f T he X]
  rfl


end Residual

section DiscretePlane

open RealPlane

variable {Z D : Type} [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  (I : D → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : D → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)
  (j : D) (f : I j ≃ Fin 2)
  (T : SplitFlagSmoothScheme (lemma47SplitAxis I e d))

local notation "axis" => lemma47SplitAxis I e d
local notation "planeFibre" => f.symm.trans (lemma47PositiveSplitFibreEquiv I e d hd he j)
local notation "P′" => (T.parabolic : Grp (Over Base))
local notation "J₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- The inducing action on a discrete-series plane is the pullback of the
actual untwisted plane action by the differential of the real block projection. -/
theorem lemma47SplitDiscretePlaneModule_real_action (k : ℕ) (hk : 0 < k) (X : T.RealParabolicLie) :
    (lemma47SplitDiscretePlaneModule I e d hd he j f k hk).action
      (lemma47OriginalSplitLeviProjection n axis
        (lemma47SplitRealParabolicTangent axis (T.parabolicRealLieEquiv X))) =
      planeDiscreteActualLieAction k
        ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Chart P′) (J := J₂)
          (T.fibreRealProjection planeFibre) X) := by
  let Y := lemma47OriginalSplitLeviProjection n axis
    (lemma47SplitRealParabolicTangent axis (T.parabolicRealLieEquiv X))
  let W := LieGroups.homLieDifferential (I := Chart P′) (J := J₂)
    (T.fibreRealProjection planeFibre) X
  change (lemma47SplitDiscretePlaneModule I e d hd he j f k hk).action Y =
    planeDiscreteActualLieAction k ((1 : ℂ) ⊗ₜ[ℝ] W)
  have h := T.fibreRealProjection_complex_differential planeFibre X
  change generalLinearMatrixLieEquiv (I := Fin 2) ((1 : ℂ) ⊗ₜ[ℝ] W) =
    Matrix.reindex (planeFibre).symm (planeFibre).symm (lemma47SplitFibreLieHom axis (d j) Y) at h
  change planeDiscreteLieAction k (lemma47SplitDerivedPlaneProjection I e d hd he j f Y) =
    planeDiscreteLieAction k
      (planeTracelessProjection (generalLinearMatrixLieEquiv (I := Fin 2) ((1 : ℂ) ⊗ₜ[ℝ] W)))
  rw [h]
  rfl

end DiscretePlane

end ClassicalFPP.SectionFour
