import ClassicalFPP.SectionFourPlaneOriginalOpposite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure

/-! The original special orthogonal compact subgroup inside the general linear group. -/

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
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

/-- The original compact subgroup, as a subgroup of the original general linear group. -/
abbrev planeOriginalCompactSubgroup : Subgroup GL := planeCompactGeneralLinear.range

local notation "K" => ↥planeOriginalCompactSubgroup

theorem mem_planeOriginalCompactSubgroup (g : GL) :
    g ∈ planeOriginalCompactSubgroup ↔ g.val ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact k.property
  · intro hg
    refine ⟨⟨g.val, hg⟩, ?_⟩
    apply Units.ext
    rfl

/-- The original defining inclusion is an isomorphism onto the compact subgroup. -/
def planeOriginalCompactEquiv : planeCompactGroup ≃* K :=
  MulEquiv.ofBijective planeCompactGeneralLinear.rangeRestrict (by
    constructor
    · intro g h hgh
      exact Subtype.ext (congrArg (fun k : K ↦ k.val.val) hgh)
    · intro k
      obtain ⟨g, hg⟩ := k.property
      exact ⟨g, Subtype.ext hg⟩)

@[simp] theorem planeOriginalCompactEquiv_val (g : planeCompactGroup) :
    (planeOriginalCompactEquiv g).val = planeCompactGeneralLinear g := rfl

theorem planeOriginalCompactEquiv_inclusion :
    planeOriginalCompactSubgroup.subtype.comp planeOriginalCompactEquiv.toMonoidHom =
      planeCompactGeneralLinear := MonoidHom.ext fun _ ↦ rfl

/-- This identification retains the subspace topologies of the actual matrix groups. -/
def planeOriginalCompactHomeomorph : planeCompactGroup ≃ₜ K := by
  let e := planeOriginalCompactEquiv
  refine ⟨e.toEquiv, ?_, ?_⟩
  · change Continuous (e : planeCompactGroup → K)
    apply continuous_induced_rng.mpr
    exact planeCompactGeneralLinear_smooth.continuous
  · apply continuous_induced_rng.mpr
    change Continuous (fun k : K ↦ (e.symm k).val)
    have hv (k : K) : (e.symm k).val = k.val.val :=
      congrArg (fun a : K ↦ a.val.val) (e.apply_symm_apply k)
    simp_rw [hv]
    exact Units.continuous_val.comp continuous_subtype_val

/-- The compact subgroup carries the original special orthogonal atlas. -/
instance planeOriginalCompactChart : ChartedSpace planeCompactRealModel K :=
  localHomeomorphPullbackChartedSpace (V := planeCompactRealModel)
    planeOriginalCompactHomeomorph.symm.isLocalHomeomorph

instance planeOriginalCompactLie : LieGroup Iₖ ∞ K :=
  localHomeomorphPullback_lieGroup (V := planeCompactRealModel)
    planeOriginalCompactEquiv.symm.toMonoidHom
    planeOriginalCompactHomeomorph.symm.isLocalHomeomorph

instance planeOriginalCompactLieRegularity : LieGroup Iₖ (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

instance planeOriginalCompactSpace : CompactSpace K := by
  refine ⟨?_⟩
  rw [← planeOriginalCompactHomeomorph.surjective.range_eq]
  exact isCompact_range planeOriginalCompactHomeomorph.continuous

theorem planeOriginalCompactEquiv_symm_smooth :
    ContMDiff Iₖ Iₖ ∞ (planeOriginalCompactEquiv.symm : K → planeCompactGroup) :=
  (localHomeomorphPullback_isLocalDiffeomorph (V := planeCompactRealModel)
    planeOriginalCompactHomeomorph.symm.isLocalHomeomorph).contMDiff

theorem planeOriginalCompactEquiv_smooth :
    ContMDiff Iₖ Iₖ ∞ (planeOriginalCompactEquiv : planeCompactGroup → K) := by
  intro g
  apply (contMDiffAt_into_pullback (V := planeCompactRealModel)
    planeOriginalCompactHomeomorph.symm.isLocalHomeomorph).mpr
  refine ⟨planeOriginalCompactHomeomorph.continuous.continuousAt, ?_⟩
  have he : (planeOriginalCompactHomeomorph.symm : K → planeCompactGroup) ∘
      (planeOriginalCompactEquiv : planeCompactGroup → K) = id :=
    funext planeOriginalCompactEquiv.symm_apply_apply
  rw [he]
  exact contMDiffAt_id

/-- The compact inclusion in the original general linear group is smooth. -/
theorem planeOriginalCompactSubtype_smooth :
    ContMDiff Iₖ Iₘ ∞ (planeOriginalCompactSubgroup.subtype : K → GL) := by
  have he : (planeOriginalCompactSubgroup.subtype : K → GL) =
      (planeCompactGeneralLinear : planeCompactGroup → GL) ∘ planeOriginalCompactEquiv.symm := by
    funext k
    exact (congrArg Subtype.val (planeOriginalCompactEquiv.apply_symm_apply k)).symm
  rw [he]
  exact planeCompactGeneralLinear_smooth.comp planeOriginalCompactEquiv_symm_smooth

end ClassicalFPP.SectionFour.RealPlane
