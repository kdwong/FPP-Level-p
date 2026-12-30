import ClassicalFPP.ParabolicCompactMultiplication
import ClassicalFPP.SectionFourOriginalCompactMeetsComponents
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourSplitFlagCompactTangentSum

/-! Smooth local factorizations for multiplication of the actual flag
parabolic and the original compact subgroup. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "K" => originalSymplecticCompactScheme n
local notation "P" => (S.parabolic : Grp (Over Base))

private local instance : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
private local instance : Smooth (K).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ (compactSymplecticCoordinateAlgebra n))))
  exact (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))
private local instance : Smooth (P).X.hom := S.parabolic_smooth
private local instance : IsAffine (P).X.left := by
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  exact isAffine_of_isAffineHom S.parabolic.arrow.hom.hom.left

/-- Every real symplectic point is locally a smooth product of a point
of the chosen flag parabolic and a point of the original compact group. -/
theorem SplitFlagSmoothScheme.realParabolicCompact_localFactorization :
    LieGroups.Manifold.HasContMDiffLocalSections ((Chart P).prod (Chart K)) (Chart SpG) ∞
      (fun u : (pt ⟶ (P).X) × (pt ⟶ (K).X) ↦
        realGroupHom S.parabolic.arrow u.1 *
          realGroupHom (originalSymplecticCompactInclusion n) u.2) := by
  let p := realGroupHom S.parabolic.arrow
  let k := realGroupHom (originalSymplecticCompactInclusion n)
  let : IsClosedImmersion S.parabolic.arrow.hom.hom.left := S.parabolic_closed
  let : CompactSpace (pt ⟶ (K).X) := compactSpace_originalCompactRealPoints n
  let : IsTopologicalGroup (pt ⟶ (SpG).X) := realPoints_isTopologicalGroup (G := (SpG).X.left)
  have hp : ContMDiff (Chart P) (Chart SpG) ∞ p := realGroupHom_smooth S.parabolic.arrow
  have hk : ContMDiff (Chart K) (Chart SpG) ∞ k :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have hpclosed : IsClosed (p.range : Set (pt ⟶ (SpG).X)) := by
    let : TopologicalSpace (points ℝ (P).X.left ℝ) := realPointsTopology (P).X.left
    let : TopologicalSpace (points ℝ (SpG).X.left ℝ) := realPointsTopology (SpG).X.left
    exact (isClosedEmbedding_realPoints_closedImmersion (H := (P).X.left) (G := (SpG).X.left)
      S.parabolic.arrow.hom.hom).isClosed_range
  have hkcompact : IsCompact (k.range : Set (pt ⟶ (SpG).X)) := isCompact_range hk.continuous
  exact hasContMDiffLocalSections_subgroup_mul p k hp hk hpclosed hkcompact
    (originalSymplecticCompactInclusion_meets_components n) S.realParabolicCompactTangent_sum

include S in
/-- Every symplectic matrix is a product of an element of the actual split
flag parabolic and a matrix in the image of the original maximal compact. -/
theorem SplitFlagSmoothScheme.exists_matrixParabolicCompact_factor
    (g : Matrix.symplecticGroup (Fin n) ℝ) :
    let e := symplecticMatrixPointEquiv ℝ ℝ n
    let k := e.toMonoidHom.comp (realGroupHom (originalSymplecticCompactInclusion n))
    ∃ p : symplecticSplitFlagParabolic c, ∃ u : k.range, p.val * u.val = g := by
  intro e k
  obtain ⟨⟨a, u⟩, hu⟩ := S.realParabolicCompact_localFactorization.surjective (e.symm g)
  have h := congrArg e hu
  rw [map_mul, e.apply_symm_apply] at h
  exact ⟨S.parabolicRealEquiv a, ⟨k u, ⟨u, rfl⟩⟩, h⟩

/-- An orthogonal element of a split flag parabolic belongs to its
opposite parabolic. -/
theorem splitFlag_mem_opposite_of_orthogonal (y : Fin n → ℝ) (p : symplecticSplitFlagParabolic y)
    (hp : p.val.val.transpose * p.val.val = 1) : p.val ∈ symplecticSplitFlagParabolic (-y) := by
  have hmul : p.val.val * (p⁻¹).val.val = 1 :=
    congrArg (fun u : symplecticSplitFlagParabolic y ↦ u.val.val) (mul_inv_cancel p)
  have htranspose : p.val.val.transpose = (p⁻¹).val.val := calc
    p.val.val.transpose = p.val.val.transpose * (p.val.val * (p⁻¹).val.val) := by rw [hmul, mul_one]
    _ = (p⁻¹).val.val := by rw [← Matrix.mul_assoc, hp, one_mul]
  let w : (Fin n → ℝ) → (Fin n ⊕ Fin n) → ℝ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
  have hw (i : Fin n ⊕ Fin n) : w (-y) i = -w y i := by
    cases i <;> simp [w, OrdinaryInduction.splitDiagonalWeights]
  intro i j h
  change -w (-y) j < -w (-y) i at h
  rw [hw, hw, neg_neg, neg_neg] at h
  change p.val.val.transpose j i = 0
  rw [htranspose]
  exact (p⁻¹).property (neg_lt_neg h)

include S in
/-- The parabolic cut out on the coarser Levi by the refined flag,
together with the original maximal compact intersection, factors every
element of the coarser Levi. -/
theorem SplitFlagSmoothScheme.exists_refinedLeviCompact_factor
    {y : Fin n → ℝ} (hle : symplecticSplitFlagParabolic c ≤ symplecticSplitFlagParabolic y) :
    let L := symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)
    let D := (symplecticSplitFlagParabolic c).comap L.subtype
    let e := symplecticMatrixPointEquiv ℝ ℝ n
    let k := e.toMonoidHom.comp (realGroupHom (originalSymplecticCompactInclusion n))
    ∀ l : L, ∃ p : D, ∃ u : k.range.comap L.subtype, p.val * u.val = l := by
  intro L D e k l
  obtain ⟨p, u, h⟩ := S.exists_matrixParabolicCompact_factor l.val
  let Q := symplecticSplitFlagParabolic y
  have hku : u.val ∈ Q := by
    rw [← inv_mul_cancel_left p.val u.val, h]
    exact Q.mul_mem (Q.inv_mem (hle p.property)) l.property.1
  have horth : u.val.val.transpose * u.val.val = 1 := by
    obtain ⟨v, hv⟩ := u.property
    rw [← hv]
    exact originalSymplecticCompactInclusion_orthogonal n v
  have huL : u.val ∈ L := ⟨hku, splitFlag_mem_opposite_of_orthogonal y ⟨u.val, hku⟩ horth⟩
  have hpL : p.val ∈ L := by
    rw [← mul_inv_cancel_right p.val u.val, h]
    exact L.mul_mem l.property (L.inv_mem huL)
  exact ⟨⟨⟨p.val, hpL⟩, p.property⟩, ⟨⟨u.val, huL⟩, u.property⟩, Subtype.ext h⟩

end ClassicalFPP.SectionFour
