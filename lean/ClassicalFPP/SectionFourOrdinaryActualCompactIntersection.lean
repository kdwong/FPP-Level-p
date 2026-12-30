import ClassicalFPP.SectionFourSplitFlagCompactFactorization
import ClassicalFPP.SectionFourOrdinaryFlagSmoothScheme
import ClassicalFPP.SectionFourOrdinaryFlagDifferential
import ClassicalFPP.SectionFourOrdinaryCompactPointInclusion

/-! The prescribed compact intersection in the original real flag. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Matrix WithConv
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "c₀" => centralRealCartanChange s hs
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "Cᵣ" => WithConv (centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ)

variable {x : Fin n → ℝ} (S : SplitFlagSmoothScheme x)
local notation "PG" => (S.parabolic : Grp (Over Base))

/-- The flag parabolic inclusion in the original defining basis. -/
def SplitFlagSmoothScheme.originalRealParabolicInclusion : (pt ⟶ (PG).X) →* (pt ⟶ (SpG).X) :=
  (E).symm.toMonoidHom.comp
    ((centralRealSplitFlagParabolic hs x).subtype.comp (S.originalParabolicRealEquiv hs).toMonoidHom)

theorem SplitFlagSmoothScheme.originalRealParabolicInclusion_matrix (a : pt ⟶ (PG).X) :
    (E) (S.originalRealParabolicInclusion hs a) = (S.originalParabolicRealEquiv hs a).val :=
  (E).apply_symm_apply _

theorem SplitFlagSmoothScheme.originalRealParabolicInclusion_eq_conj :
    S.originalRealParabolicInclusion hs =
      (MulAut.conj ((E).symm c₀)).toMonoidHom.comp (realGroupHom S.parabolic.arrow) := by
  apply MonoidHom.ext
  intro a
  apply (E).injective
  rw [S.originalRealParabolicInclusion_matrix]
  let e := centralRealSplitFlagMixedEquiv hs x
  let v := (e.symm (S.parabolicRealEquiv a)).val
  let z := realGroupHom S.parabolic.arrow a
  have hv := congrArg Subtype.val (e.apply_symm_apply (S.parabolicRealEquiv a))
  change c₀⁻¹ * v * (c₀⁻¹)⁻¹ = (E) z at hv
  rw [inv_inv] at hv
  change v = (E) (MulAut.conj ((E).symm c₀) z)
  calc
    v = c₀ * (c₀⁻¹ * v * c₀) * c₀⁻¹ := by group
    _ = c₀ * (E) z * c₀⁻¹ := congrArg (fun y ↦ c₀ * y * c₀⁻¹) hv
    _ = _ := by simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- The embedding of the compact inducing group has the prescribed defining matrix. -/
theorem centralOrdinaryCompactRealInclusion_matrix (z : Cᵣ) :
    ((E) (k₀ (i₀ z))).val = centralOriginalOrdinaryCompactPointMatrix s hs ℝ z.ofConv := by
  let e := Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)
  let q := BialgHom.mapDomain (centralOriginalOrdinaryCompactRestriction s hs).hom z
  have he : e.symm (i₀ z) = q := e.symm_apply_apply q
  rw [originalSymplecticCompactInclusion_matrix, originalRealCompactPointMatrix, he,
    centralOriginalOrdinaryCompactPointMatrix,
    centralOriginalOrdinaryGenericMatrix_restriction, Matrix.map_map]
  rfl

private theorem originalCompact_inclusion_inj : Function.Injective (k₀ : (pt ⟶ (KG).X) → _) := by
  intro a b h
  apply (Over.forget Base).map_injective
  apply (cancel_mono (originalSymplecticCompactInclusion n).hom.hom.left).mp
  exact congrArg (fun q : pt ⟶ (SpG).X ↦ q.left) h

section Chosen

variable {j b : ℕ} (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- For an associated flag the real points of the same compact inducing group give exactly
the common points of the original parabolic and maximal compact group. -/
theorem SplitFlagSmoothScheme.exists_associatedOrdinaryCompactIntersection
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (r : centralSplitFunctions s hs)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (y : centralSplitFunctions s hs)
    (hry : ∀ i j : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) r.val i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) r.val j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y.val i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y.val j)
    (F : SplitFlagSmoothScheme y.val) :
    ∃ j₀ : Cᵣ →* (pt ⟶ (F.parabolic : Grp (Over Base)).X),
      (∀ z, F.originalRealParabolicInclusion hs (j₀ z) = k₀ (i₀ z)) ∧
      ∀ (a : pt ⟶ (F.parabolic : Grp (Over Base)).X) (u : pt ⟶ (KG).X),
        F.originalRealParabolicInclusion hs a = k₀ u → ∃ z, j₀ z = a ∧ i₀ z = u := by
  let Kₘ := symplecticOrthogonalSubgroup (Fin n)
  let kM (u : pt ⟶ (KG).X) : Kₘ := ⟨(E) (k₀ u),
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr (originalSymplecticCompactInclusion_orthogonal n u)⟩
  let M := ((E).toMonoidHom.comp k₀).comp i₀
  have hcomp (u : Kₘ) := centralRealSplitFlagParabolic_compact_iff_of_same_signed_eigenspaces
    hs r.val y.val hry u
  have h (z : Cᵣ) : M z ∈ centralRealSplitFlagParabolic hs y.val :=
    (hcomp (kM (i₀ z))).mp <|
    (centralOrdinaryFlag_compact_iff_realPoint hs hpos mu hmu hlen hform J r hr (kM (i₀ z))).mpr
      ⟨z.ofConv, (centralOrdinaryCompactRealInclusion_matrix hs z).symm⟩
  let a₀ := F.originalParabolicRealEquiv hs
  let j₀ := a₀.symm.toMonoidHom.comp (M.codRestrict _ h)
  have hj (z : Cᵣ) : (a₀ (j₀ z)).val = M z :=
    congrArg Subtype.val (a₀.apply_symm_apply ⟨M z, h z⟩)
  have hcomm (z : Cᵣ) : F.originalRealParabolicInclusion hs (j₀ z) = k₀ (i₀ z) :=
    (E).injective ((F.originalRealParabolicInclusion_matrix hs (j₀ z)).trans (hj z))
  refine ⟨j₀, hcomm, ?_⟩
  intro a u hau
  have ha : (a₀ a).val = (kM u).val := by
    rw [← F.originalRealParabolicInclusion_matrix hs a, hau]
  obtain ⟨q, hq⟩ :=
    (centralOrdinaryFlag_compact_iff_realPoint hs hpos mu hmu hlen hform J r hr (kM u)).mp
      ((hcomp (kM u)).mpr (ha ▸ (a₀ a).property))
  let z : Cᵣ := toConv q
  have he : k₀ (i₀ z) = k₀ u :=
    (E).injective (Subtype.ext ((centralOrdinaryCompactRealInclusion_matrix hs z).trans hq))
  exact ⟨z, a₀.injective (Subtype.ext ((hj z).trans ((congrArg (E) he).trans ha.symm))),
    (originalCompact_inclusion_inj (n := n)) he⟩

/-- The real points of the prescribed compact inducing group give exactly
the common points of the original parabolic and maximal compact group. -/
theorem SplitFlagSmoothScheme.exists_originalOrdinaryCompactIntersection
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (r : centralSplitFunctions s hs)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (F : SplitFlagSmoothScheme r.val) :
    ∃ j₀ : Cᵣ →* (pt ⟶ (F.parabolic : Grp (Over Base)).X),
      (∀ z, F.originalRealParabolicInclusion hs (j₀ z) = k₀ (i₀ z)) ∧
      ∀ (a : pt ⟶ (F.parabolic : Grp (Over Base)).X) (u : pt ⟶ (KG).X),
        F.originalRealParabolicInclusion hs a = k₀ u → ∃ z, j₀ z = a ∧ i₀ z = u :=
  F.exists_associatedOrdinaryCompactIntersection hs hpos mu hmu hlen hform J r hr r
    (fun _ _ ↦ Iff.rfl)

end Chosen

end ClassicalFPP.SectionFour
