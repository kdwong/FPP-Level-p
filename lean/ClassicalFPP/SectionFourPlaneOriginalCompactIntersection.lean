import ClassicalFPP.SectionFourPlaneOriginalCompactGroup
import ClassicalFPP.TypeATwoBlockCompactAtlas

/-! The determinant-one parabolic compact intersection with its original topology. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "GL" => Matrix.GeneralLinearGroup (Fin 3) ℝ
local notation "O" => typeAGeneralLinearOrthogonalSubgroup (Fin 3)
local notation "C₀" => ↥(planeRealParabolicGroup ⊓ O)

/-- The original compact inducing subgroup. -/
abbrev planeOriginalCompactIntersection : Subgroup GL :=
  planeRealParabolicGroup ⊓ planeOriginalCompactSubgroup

local notation "C" => ↥planeOriginalCompactIntersection

/-- The tangent space of the full orthogonal compact intersection. The first
factor is the zero-dimensional tangent space of the orthogonal line. -/
abbrev planeOriginalIntersectionModel :=
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 1) ℝ)) ×
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ))

local notation "I𝚌" => 𝓘(ℝ, planeOriginalIntersectionModel)

private local instance fullIntersectionChart : ChartedSpace planeOriginalIntersectionModel C₀ :=
  twoBlockParabolicCompactChartedSpace planeBlockIndices

private local instance fullIntersectionLie : LieGroup I𝚌 ∞ C₀ :=
  lieGroup_twoBlockParabolicCompact planeBlockIndices

private local instance fullIntersectionCompact : CompactSpace C₀ :=
  compactSpace_twoBlockParabolicCompact planeBlockIndices

/-- The identity on the original matrices embeds the special orthogonal
intersection in the full orthogonal intersection. -/
def planeOriginalIntersectionInclusion : C →* C₀ :=
  Subgroup.inclusion (by
    intro g hg
    refine ⟨hg.1, ?_⟩
    change g ∈ O
    rw [mem_typeAGeneralLinearOrthogonalSubgroup]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp
      ((mem_planeOriginalCompactSubgroup g).mp hg.2)).1)

private theorem intersectionInclusion_embedding :
    Topology.IsEmbedding planeOriginalIntersectionInclusion :=
  .of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val .subtypeVal

private theorem intersectionInclusion_range :
    Set.range planeOriginalIntersectionInclusion = {g : C₀ | g.val.val.det = 1} := by
  ext g
  constructor
  · rintro ⟨c, rfl⟩
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp
      ((mem_planeOriginalCompactSubgroup c.val).mp c.property.2)).2
  · intro hg
    exact ⟨⟨g.val, ⟨g.property.1, (mem_planeOriginalCompactSubgroup g.val).mpr
      (Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property.2, hg⟩)⟩⟩, rfl⟩

private theorem fullIntersection_det_square (g : C₀) : g.val.val.det ^ 2 = 1 := by
  have h := congrArg Matrix.det
    ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      ((mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property.2))
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using h

private theorem intersectionInclusion_open :
    Topology.IsOpenEmbedding planeOriginalIntersectionInclusion := by
  refine ⟨intersectionInclusion_embedding, ?_⟩
  rw [intersectionInclusion_range]
  have he : {g : C₀ | g.val.val.det = 1} = {g : C₀ | 0 < g.val.val.det} := by
    ext g
    have h := fullIntersection_det_square g
    constructor
    · intro hg
      change g.val.val.det = 1 at hg
      change 0 < g.val.val.det
      rw [hg]; norm_num
    · intro hg
      change 0 < g.val.val.det at hg
      change g.val.val.det = 1
      nlinarith
  rw [he]
  exact isOpen_lt continuous_const
    (Units.continuous_val.comp continuous_subtype_val).matrix_det

/-- The original intersection inherits the full intersection atlas through
its open inclusion, without altering its subgroup or topology. -/
instance planeOriginalIntersectionChart : ChartedSpace planeOriginalIntersectionModel C :=
  localHomeomorphPullbackChartedSpace (V := planeOriginalIntersectionModel)
    intersectionInclusion_open.isLocalHomeomorph

instance planeOriginalIntersectionLie : LieGroup I𝚌 ∞ C :=
  localHomeomorphPullback_lieGroup (V := planeOriginalIntersectionModel)
    planeOriginalIntersectionInclusion intersectionInclusion_open.isLocalHomeomorph

instance planeOriginalIntersectionLieRegularity : LieGroup I𝚌 (minSmoothness ℝ 3) C :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

instance planeOriginalIntersectionCompact : CompactSpace C := by
  apply Topology.IsClosedEmbedding.compactSpace
    (f := planeOriginalIntersectionInclusion)
  refine ⟨intersectionInclusion_embedding, ?_⟩
  rw [intersectionInclusion_range]
  exact isClosed_eq
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
    continuous_const

theorem planeOriginalIntersectionInclusion_smooth :
    ContMDiff I𝚌 I𝚌 ∞ planeOriginalIntersectionInclusion :=
  (localHomeomorphPullback_isLocalDiffeomorph (V := planeOriginalIntersectionModel)
    intersectionInclusion_open.isLocalHomeomorph).contMDiff

/-- The inclusion of the original compact inducing group into the original
general linear group is smooth. -/
theorem planeOriginalIntersectionSubtype_smooth :
    ContMDiff I𝚌 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      planeOriginalCompactIntersection.subtype := by
  exact (contMDiff_twoBlockCompactMaps planeBlockIndices).2.2.comp
    planeOriginalIntersectionInclusion_smooth

end ClassicalFPP.SectionFour.RealPlane
