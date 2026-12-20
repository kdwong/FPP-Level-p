import ClassicalFPP.SectionFourPlaneOriginalCompactIntersection
import ClassicalFPP.SectionFourPlaneOriginalTangentSum
import ClassicalFPP.OriginalParameterCompactAction

/-! Normalized induction from the actual plane Levi on the original compact space. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.NormalizedParabolic
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance inductionReal (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

private local instance inductionTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "GL₃" => Matrix.GeneralLinearGroup (Fin 3) ℝ
local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I𝚌" => 𝓘(ℝ, planeOriginalIntersectionModel)
local notation "C" => ↥planeOriginalCompactIntersection

abbrev planeOriginalPlaneCompact := typeAGeneralLinearOrthogonalSubgroup (Fin 2)
abbrev planeOriginalPlaneCompactModel :=
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ))

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

instance planeOriginalPlaneCompactChart :
    ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
  typeAOrthogonalChartedSpace 0

instance planeOriginalPlaneCompactLie : LieGroup Iₒ ∞ planeOriginalPlaneCompact :=
  lieGroup_typeAOrthogonal 0

instance planeOriginalPlaneCompactLieRegularity :
    LieGroup Iₒ (minSmoothness ℝ 3) planeOriginalPlaneCompact :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

instance planeOriginalPlaneCompactSpace : CompactSpace planeOriginalPlaneCompact :=
  compactSpace_typeAGeneralLinearOrthogonalSubgroup 0

private abbrev inclusionP : C →* planeRealParabolicGroup :=
  Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeRealParabolicGroup
    from inf_le_left)

private abbrev inclusionK : C →* planeOriginalCompactSubgroup :=
  Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeOriginalCompactSubgroup
    from inf_le_right)

private theorem planeOriginalLeviProjection_orthogonal (c : C) :
    planeOriginalLeviProjection (inclusionP c) ∈ planeOriginalPlaneCompact := by
  let c₀ := planeOriginalIntersectionInclusion c
  let l := parabolicCompactLeviEquiv planeRealWeights c₀
  have hr := DFunLike.congr_fun
    (parabolicCompactLeviEquiv_retraction planeRealWeights) c₀
  have he : typeATwoBlockLeviMulEquiv planeBlockIndices
      (leviBlocks planeBlockIndices (inclusionP c)) = l.val := by
    change typeATwoBlockLeviMulEquiv planeBlockIndices
      ((typeATwoBlockLeviMulEquiv planeBlockIndices).symm
        (typeAParabolicLeviRetraction planeRealWeights (inclusionP c))) = l.val
    exact (MulEquiv.apply_symm_apply _ _).trans hr
  exact ((typeATwoBlockLeviMulEquiv_mem_orthogonal_iff planeBlockIndices _).mp
    (show (typeATwoBlockLeviMulEquiv planeBlockIndices
      (leviBlocks planeBlockIndices (inclusionP c))).val ∈
        typeAGeneralLinearOrthogonalSubgroup (Fin 3) by rw [he]; exact l.property)).2

/-- Restriction of the original plane Levi projection to the original
compact inducing subgroup. -/
def planeOriginalCompactPlaneProjection : C →* planeOriginalPlaneCompact where
  toFun c := ⟨planeOriginalLeviProjection (inclusionP c),
    planeOriginalLeviProjection_orthogonal c⟩
  map_one' := Subtype.ext (map_one planeOriginalLeviProjection)
  map_mul' c d := Subtype.ext (map_mul planeOriginalLeviProjection (inclusionP c) (inclusionP d))

theorem planeOriginalCompactPlaneProjection_smooth :
    ContMDiff I𝚌 Iₒ ∞ planeOriginalCompactPlaneProjection := by
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
  exact (planeOriginalLeviProjection_smooth.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

private theorem planeOriginalBlockLog_compact :
    (blockLog planeBlockIndices).comp inclusionP = 1 := by
  apply MonoidHom.ext
  intro c
  exact DFunLike.congr_fun (blockLog_comp_compact_eq_one planeBlockIndices)
    (planeOriginalIntersectionInclusion c)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The smooth locally finite vectors in the original compact induced
representation. This representation is independent of both split parameters. -/
def planeOriginalCompactInduction (ρ : Representation ℂ planeOriginalPlaneCompact D) :=
  smoothLocallyFinitePart Iₖ
    (coind inclusionK (ρ.comp planeOriginalCompactPlaneProjection))

abbrev planeOriginalCompactInducedSpace (ρ : Representation ℂ planeOriginalPlaneCompact D) :=
  (planeOriginalCompactInduction ρ).toSubmodule

instance planeOriginalCompactInducedAddCommGroup (ρ : Representation ℂ planeOriginalPlaneCompact D) :
    AddCommGroup (planeOriginalCompactInducedSpace ρ) :=
  Submodule.addCommGroup (R := ℂ) _

/-- Normalized parabolic induction supplies an actual ambient Lie action
on the same original compact space for all parameters. It has the original
compact differential, compact covariance, and parabolic evaluation. -/
theorem exists_planeOriginalCompactInducedAction
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (h : IsHarishChandraModule (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (x t : ℂ) :
    let W := planeOriginalCompactInducedSpace ρ
    let π := (planeOriginalCompactInduction ρ).toRepresentation
    ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ GL₃) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ u X (f : W), π u (Γ X f) =
        Γ (complexifiedGroupAdjoint (I := Iₘ) planeOriginalCompactSubgroup.subtype u X)
          (π u f)) ∧
      (∀ Z : GroupLieAlgebra Iₖ planeOriginalCompactSubgroup,
        Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeOriginalCompactSubgroup.subtype Z) =
        smoothLocallyFiniteDifferential
          (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ)
            (coind inclusionK (ρ.comp planeOriginalCompactPlaneProjection))) Z) ∧
      (∀ Y : GroupLieAlgebra Iₚ planeRealParabolicGroup, ∀ f : W,
        (Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
          planeRealParabolicGroup.subtype Y) f).val.val 1 =
            planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] Y) (f.val.val 1)) := by
  let : CompleteSpace planeOriginalPlaneCompactModel := FiniteDimensional.complete ℝ _
  let : SecondCountableTopology planeRealParabolicGroup :=
    blockParabolicSecondCountable planeBlockIndices
  exact exists_parameterCompactLieAction
    planeRealParabolicGroup planeRealParabolicGroup planeOriginalCompactSubgroup le_rfl
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1
    planeOriginalCompactSubtype_smooth planeOriginalIntersectionSubtype_smooth
    planeOriginalParabolicCompact_tangent_sum
    (MonoidHom.id GL₃) contMDiff_id
    (by rw [LieGroups.homLieDifferential_id]; exact Function.injective_id)
    planeOriginalLeviProjection planeOriginalLeviProjection_smooth
    planeOriginalPlaneCompact.subtype planeOriginalCompactPlaneProjection
    planeOriginalCompactPlaneProjection_smooth (MonoidHom.ext fun _ ↦ rfl)
    ρ (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) h
    (blockLog planeBlockIndices) (contMDiff_blockLog planeBlockIndices)
    planeOriginalBlockLog_compact (planeExponentFunctional x t)

/-- The same original compact induction, regarded as a representation of
the original special orthogonal group through its defining isomorphism. -/
def planeOriginalSpecialOrthogonalInduction
    (ρ : Representation ℂ planeOriginalPlaneCompact D) :
    Representation ℂ planeCompactGroup (planeOriginalCompactInducedSpace ρ) :=
  (planeOriginalCompactInduction ρ).toRepresentation.comp
    planeOriginalCompactEquiv.toMonoidHom

theorem planeOriginalSpecialOrthogonalInduction_smooth
    (ρ : Representation ℂ planeOriginalPlaneCompact D) :
    IsSmoothLocallyFinite (I := Iₖ) (planeOriginalSpecialOrthogonalInduction ρ) :=
  (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ)
    (coind inclusionK (ρ.comp planeOriginalCompactPlaneProjection))).comp
      planeOriginalCompactEquiv.toMonoidHom planeOriginalCompactEquiv_smooth

/-- Evaluation at the identity in the original compact realization. -/
def planeOriginalCompactEvaluation (ρ : Representation ℂ planeOriginalPlaneCompact D) :
    planeOriginalCompactInducedSpace ρ →ₗ[ℂ] D where
  toFun f := f.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Both actual compact differentiation and actual parabolic evaluation
hold after identifying the original compact subgroup with SO(3). -/
theorem exists_planeOriginalSpecialOrthogonalAction
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (h : IsHarishChandraModule (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (x t : ℂ) :
    let W := planeOriginalCompactInducedSpace ρ
    let π := planeOriginalSpecialOrthogonalInduction ρ
    ∃ Γ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ GL₃) →ₗ⁅ℂ⁆ Module.End ℂ W,
      (∀ g X (f : W), π g (Γ X f) =
        Γ (complexifiedGroupAdjoint (I := Iₘ) planeCompactGeneralLinear g X) (π g f)) ∧
      (∀ Z : GroupLieAlgebra Iₖ planeCompactGroup,
        Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeCompactGeneralLinear Z) =
        smoothLocallyFiniteDifferential (planeOriginalSpecialOrthogonalInduction_smooth ρ) Z) ∧
      (∀ Y : GroupLieAlgebra Iₚ planeRealParabolicGroup, ∀ f : W,
        planeOriginalCompactEvaluation ρ
          (Γ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
            planeRealParabolicGroup.subtype Y) f) =
          planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] Y)
            (planeOriginalCompactEvaluation ρ f)) := by
  obtain ⟨Γ, hcov, hK, hP⟩ := exists_planeOriginalCompactInducedAction ρ σ h x t
  refine ⟨Γ, fun g X f ↦ hcov (planeOriginalCompactEquiv g) X f, ?_, hP⟩
  intro Z
  have hd := smoothLocallyFiniteDifferential_comp_hom (I := Iₖ) (J := Iₖ)
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ)
      (coind inclusionK (ρ.comp planeOriginalCompactPlaneProjection)))
    planeOriginalCompactEquiv.toMonoidHom planeOriginalCompactEquiv_smooth Z
  have he := LieGroups.homLieDifferential_comp planeOriginalCompactEquiv.toMonoidHom
    planeOriginalCompactSubgroup.subtype
    planeOriginalCompactEquiv_smooth planeOriginalCompactSubtype_smooth
  rw [planeOriginalCompactEquiv_inclusion] at he
  rw [he]
  exact (hK _).trans hd.symm

/-- The translates of identity evaluation separate vectors in the
original compact induced representation. -/
theorem planeOriginalCompactEvaluation_separates
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (f : planeOriginalCompactInducedSpace ρ)
    (hf : ∀ g, planeOriginalCompactEvaluation ρ
      (planeOriginalSpecialOrthogonalInduction ρ g f) = 0) : f = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  obtain ⟨g, rfl⟩ := planeOriginalCompactEquiv.surjective k
  change f.val.val (planeOriginalCompactEquiv g) = 0
  have hg := hf g
  change f.val.val (1 * planeOriginalCompactEquiv g) = 0 at hg
  simpa only [one_mul] using hg

end ClassicalFPP.SectionFour.RealPlane

