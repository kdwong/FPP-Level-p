import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSplitFlagSmoothScheme
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicMatrixPolar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import ClassicalFPP.RetainedTypeAGeneralLinearUnimodular
import ClassicalFPP.RetainedHalfModularCharacter

/-! Unimodularity of the original real split flag Levi. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Matrix Topology TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj MatrixOrder Matrix.Norms.L2Operator NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ

private local instance flagLeviPointsTopologicalGroup (Q : Grp (Over Base)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

private theorem modularCharacter_eq_one_of_adjoint_stable
    {Q : Grp (Over Base)} [IsAffine Q.X.left] [LocallyCompactSpace (pt ⟶ Q.X)] {d : ℕ}
    (f : Q ⟶ GeneralLinear.groupScheme ℝ d) [IsClosedImmersion f.hom.hom.left]
    (hstar : ∀ x : pt ⟶ Q.X, ∃ y : pt ⟶ Q.X,
      generalLinearRealPointHom Q.X.left d f y = star (generalLinearRealPointHom Q.X.left d f x))
    (x : pt ⟶ Q.X) : Measure.modularCharacter x = 1 := by
  let M := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let R : (pt ⟶ Q.X) →* Mˣ := generalLinearRealPointHom Q.X.left d f
  let : TopologicalSpace (points ℝ Q.X.left ℝ) := realPointsTopology Q.X.left
  have hR : IsEmbedding R := (isClosedEmbedding_generalLinearRealPointHom Q.X.left d f).isEmbedding
  let : SecondCountableTopology Mˣ :=
    (Units.isOpenEmbedding_val (R := M)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (pt ⟶ Q.X) := hR.secondCountableTopology
  choose adj hadj using hstar
  let b (z : pt ⟶ Q.X) := (adj z)⁻¹
  have hb (z : pt ⟶ Q.X) : R (b z) = (star (R z))⁻¹ := by
    rw [show b z = (adj z)⁻¹ from rfl, map_inv]
    exact congrArg Inv.inv (hadj z)
  have haa : Function.Involutive b := by
    intro z
    apply hR.injective
    rw [hb, hb, star_inv, star_star, inv_inv]
  let θ : MulAut (pt ⟶ Q.X) :=
    { toFun := b, invFun := b, left_inv := haa, right_inv := haa
      map_mul' := fun y z ↦ hR.injective (by
        rw [hb, map_mul R y z, star_mul, _root_.mul_inv_rev, map_mul, hb, hb]) }
  have hθ (z : pt ⟶ Q.X) : R (θ z) = (star (R z))⁻¹ := hb z
  have hθc : Continuous θ := by
    apply hR.continuous_iff.mpr
    change Continuous (fun z ↦ R (θ z))
    simp only [hθ]
    exact hR.continuous.star.inv
  let Θ : (pt ⟶ Q.X) ≃ₜ* (pt ⟶ Q.X) :=
    { θ with continuous_toFun := hθc, continuous_invFun := hθc }
  let δ := Measure.modularCharacter (G := pt ⟶ Q.X)
  have hs (z : pt ⟶ Q.X) (hz : star (R z) = R z) : δ z = 1 := by
    have he : Θ z = z⁻¹ := hR.injective (by
      change R (θ z) = R z⁻¹
      rw [hθ, hz, map_inv])
    have h := modularCharacter_continuousMulEquiv Θ z
    change δ (Θ z) = δ z at h
    rw [he] at h
    have hsq : δ z * δ z = 1 := by
      nth_rw 1 [← h]
      rw [← map_mul, inv_mul_cancel, map_one]
    exact (mul_self_inj (zero_le : 0 ≤ δ z) (zero_le : 0 ≤ (1 : ℝ≥0))).mp
      (hsq.trans (one_mul (1 : ℝ≥0)).symm)
  let C := cartanFixedSubgroup θ
  let : CompactSpace C := by
    let j (A : Matrix.orthogonalGroup (Fin d) ℝ) : Mˣ :=
      ⟨A, (A : M)ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp A.property,
        (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp A.property⟩
    have hj : Continuous j :=
      Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩
    let : CompactSpace (Matrix.orthogonalGroup (Fin d) ℝ) :=
      isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup_matrix (Fin d))
    have hC : (C : Set (pt ⟶ Q.X)) = R ⁻¹' Set.range j := by
      ext g
      change θ g = g ↔ ∃ A, j A = R g
      rw [← hR.injective.eq_iff, hθ, inv_eq_iff_eq_inv]
      constructor
      · intro h
        have hm : (R g : M)ᵀ = (↑((R g)⁻¹) : M) := by
          rw [← h]
          exact (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
        refine ⟨⟨R g, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr ?_⟩, Units.ext rfl⟩
        rw [hm]
        exact (R g).val_inv
      · rintro ⟨A, h⟩
        rw [← h]
        exact Units.ext (Matrix.conjTranspose_eq_transpose_of_trivial _)
    apply (isCompact_iff_compactSpace (s := (C : Set (pt ⟶ Q.X)))).mp
    rw [hC]
    exact (isClosedEmbedding_generalLinearRealPointHom Q.X.left d f).isProperMap.isCompact_preimage
      (isCompact_range hj)
  have hc (k : C) : δ k.val = 1 := by
    have hh := halfModularCharacter_eq_one_of_compact C.subtype continuous_subtype_val k
    have he := congrArg (fun z : ℂˣ ↦ (z.val).re) hh
    change ((halfModularCharacter k.val : ℂˣ) : ℂ).re = 1 at he
    rw [halfModularCharacter_coe, Complex.ofReal_re] at he
    apply NNReal.coe_injective
    change (δ k.val : ℝ) = 1
    calc
      (δ k.val : ℝ) = (Real.sqrt (δ k.val : ℝ)) ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg _)).symm
      _ = 1 := by rw [he, one_pow]
  have hval (z : pt ⟶ Q.X) : (R (θ z)⁻¹ : M) = star (R z : M) := by
    rw [map_inv,hθ, inv_inv]
    rfl
  obtain ⟨a, _, hpos, _, hk, _⟩ := exists_squarePolarFactor_of_positive_roots R
    ((Units.isOpenEmbedding_val (R := M)).isEmbedding.comp hR) θ hval
    (fun z ↦ z ∈ connectedComponent (1 : pt ⟶ Q.X))
    (fun z hz ↦ exists_realPoint_posDef_sqrt_mem_connectedComponent Q f z hz)
  have hsa : star (R (a x)) = R (a x) := Units.ext (hpos x).isSelfAdjoint.star_eq
  have hx := hc ⟨_, hk x⟩
  change δ (x * (a x ^ 2)⁻¹) = 1 at hx
  change δ x = 1
  simpa only [map_mul, map_inv, map_pow, hs _ hsa, one_pow, inv_one, mul_one] using hx


variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "L" => (S.levi : Grp (Over Base))
local notation "ρ" => bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
local notation "Ax" => Fin n ⊕ Fin n

private local instance flagLeviAlgebraicClosed : IsClosedImmersion S.levi.arrow.hom.hom.left :=
  S.levi_closed
private local instance flagLeviAlgebraicAffine : IsAffine (L).X.left :=
  isAffine_of_isAffineHom S.levi.arrow.hom.hom.left
private local instance flagLeviAlgebraicSmooth : Smooth (L).X.hom := S.levi_smooth
private local instance flagLeviPointsLocallyCompact : LocallyCompactSpace (pt ⟶ (L).X) :=
  ChartedSpace.locallyCompactSpace
    (H := Fin (realPointsDimension (L).X.left) → ℝ) (M := pt ⟶ (L).X)

private local instance flagLeviDefiningClosed : IsClosedImmersion (ρ).hom.hom.left :=
  CommHopfAlgCat.isClosedImmersion_quotientSpecι
    (GeneralLinear.coordinateHopfAlgebra ℝ (n + n)) (bilinearStabilizerHopfIdeal (symplecticFormMatrix ℝ n))

/-- The original real split flag Levi is unimodular. Its signed defining
matrix realization is closed under transpose, so polar decomposition
takes place in the original real group. -/
theorem SplitFlagSmoothScheme.levi_modularCharacter_eq_one (x : pt ⟶ (L).X) :
    Measure.modularCharacter x = 1 := by
  let f := S.levi.arrow ≫ (ρ)
  let : IsClosedImmersion f.hom.hom.left := by
    dsimp only [f, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  apply modularCharacter_eq_one_of_adjoint_stable f _ x
  intro z
  let l := S.leviRealEquiv z
  let B : Matrix Ax Ax ℝ := l.val.valᵀ
  have hB : B ∈ Matrix.symplecticGroup (Fin n) ℝ := SymplecticGroup.transpose_mem l.val.property
  let g : Matrix.symplecticGroup (Fin n) ℝ := ⟨B, hB⟩
  have hLevi : g ∈ symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c) := by
    rw [mem_symplecticSplitFlagLevi_iff_commute]
    have hcomm := (mem_symplecticSplitFlagLevi_iff_commute c l.val).mp l.property
    apply (commute_realDiagonal_iff_support w g.val).mpr
    intro i k hik
    exact (commute_realDiagonal_iff_support w l.val.val).mp hcomm k i hik.symm
  let y := S.leviRealEquiv.symm ⟨g, hLevi⟩
  have hy : (symplecticMatrixPointEquiv ℝ ℝ n (y ≫ S.levi.arrow.hom.hom)).val = B :=
    congrArg (fun z : ↥(symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c)) ↦ z.val.val)
      (S.leviRealEquiv.apply_symm_apply ⟨g, hLevi⟩)
  refine ⟨y, Units.ext ?_⟩
  ext i k
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
  change (generalLinearPointHom (SpG).X.left (n + n) ℝ (ρ) (y ≫ S.levi.arrow.hom.hom)).val
      (finSumFinEquiv i) (finSumFinEquiv k) =
    (generalLinearPointHom (SpG).X.left (n + n) ℝ (ρ) (z ≫ S.levi.arrow.hom.hom)).val
      (finSumFinEquiv k) (finSumFinEquiv i)
  rw [symplecticDefiningPoint_entry, symplecticDefiningPoint_entry, hy]
  rfl

end ClassicalFPP.SectionFour
