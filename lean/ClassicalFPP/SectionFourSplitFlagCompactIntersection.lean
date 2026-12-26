import ClassicalFPP.SectionFourSplitFlagFibreCompact
import ClassicalFPP.SectionFourOriginalCompactSchemeInclusion
import ClassicalFPP.SectionFourTrivialSmoothCompact

/-! Real points of the intersection of the split parabolic with the
original maximal compact subgroup. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix LieAlgebra WithConv
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "realToComplex" => Complex.ofRealHom

variable {n : ℕ} {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

local notation "K" => originalSymplecticCompactScheme n
local notation "P" => (S.parabolic : Grp (Over Base))
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "C" => lemma47SplitCompactCoordinate c
local notation "i" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "j" => realGroupHom S.parabolic.arrow
local notation "u" => lemma47SplitCompactRealInclusion c
local notation "M" => symplecticMatrixPointEquiv ℝ ℝ n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c

private theorem originalCompactInclusion_injective :
    Function.Injective i := by
  intro k l h
  apply Over.OverMorphism.ext
  apply (cancel_mono (originalSymplecticCompactInclusion n).hom.hom.left).mp
  exact congrArg Over.Hom.left h

private theorem splitCompactInclusion_matrix (q : WithConv (C →ₐ[ℝ] ℝ)) :
    (lemma47SplitCompactPointsEquiv c (complexPoint C q.ofConv)).val =
      (M (i (u q))).val.map realToComplex := by
  rw [originalSymplecticCompactInclusion_matrix, ← compactSymplecticDefiningPoints_realPoint n (u q),
    compactSymplecticDefiningPoints_matrix, lemma47SplitCompactRealInclusion_evaluation,
    lemma47SplitCompactPointsEquiv_matrix, ← lemma47SplitCompactComplexGenericMatrix_restriction,
    Matrix.map_map]
  rfl

/-- The real rational compact split stabilizer is exactly the part of the
original maximal compact subgroup whose image belongs to the actual
split flag parabolic. -/
theorem SplitFlagSmoothScheme.realCompactInclusion_range_iff (k : pt ⟶ (K).X) :
    k ∈ (u).range ↔ i k ∈ (j).range := by
  constructor
  · rintro ⟨q, rfl⟩
    let A := M (i (u q))
    have h := (lemma47SplitCompactPointsEquiv c (complexPoint C q.ofConv)).property.2.2
    rw [splitCompactInclusion_matrix, lemma47ComplexSplitElement_matrix] at h
    change Commute (A.val.map realToComplex)
      ((Matrix.diagonal (fun a ↦ realToComplex (w a))).map (algebraMap ℂ ℂ)) at h
    have hm : ((Matrix.diagonal (fun a ↦ realToComplex (w a))).map (algebraMap ℂ ℂ)) =
        (Matrix.diagonal (fun a ↦ realToComplex (w a))) := by
      rw [Algebra.algebraMap_self]
      rfl
    rw [hm] at h
    have hs := (commute_realDiagonal_iff_support w _).mp h
    have hA : A ∈ symplecticSplitFlagParabolic c := by
      intro a b hlt
      have hab : w a ≠ w b := ne_of_lt (neg_lt_neg_iff.mp hlt)
      exact Complex.ofReal_injective ((hs a b hab).trans (map_zero realToComplex).symm)
    let p : symplecticSplitFlagParabolic c := ⟨A, hA⟩
    refine ⟨S.parabolicRealEquiv.symm p, (M).injective ?_⟩
    change (S.parabolicRealEquiv (S.parabolicRealEquiv.symm p)).val = A
    exact congrArg Subtype.val (S.parabolicRealEquiv.apply_symm_apply p)
  · rintro ⟨x, hx⟩
    have hO := originalSymplecticCompactInclusion_orthogonal n k
    dsimp only at hO
    rw [← hx] at hO
    change (S.parabolicRealEquiv x).val.val.transpose * (S.parabolicRealEquiv x).val.val = 1 at hO
    obtain ⟨q, hq⟩ := S.exists_realCompactPoint_of_orthogonal x hO
    refine ⟨toConv q, originalCompactInclusion_injective ((M).injective (Subtype.ext ?_))⟩
    have h := (splitCompactInclusion_matrix (c := c) (toConv q)).symm.trans hq
    change (M (i (u (toConv q)))).val.map realToComplex = (M (j x)).val.map realToComplex at h
    rw [hx] at h
    exact Matrix.ext fun a b ↦ Complex.ofReal_injective
      (congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ X a b) h)



private def flagParabolicRangeEquiv : (pt ⟶ (P).X) ≃* ↥((j).range) :=
  MulEquiv.ofBijective (j).rangeRestrict
    ⟨fun _ _ h ↦ subgroupSchemePoints_injective (symplecticGroupScheme ℝ n) S.parabolic pt
      (congrArg Subtype.val h), (j).rangeRestrict_surjective⟩

/-- The compact split stabilizer included in the actual real parabolic. -/
def SplitFlagSmoothScheme.compactParabolicInclusion :
    WithConv (C →ₐ[ℝ] ℝ) →* (pt ⟶ (P).X) :=
  (flagParabolicRangeEquiv S).symm.toMonoidHom.comp (((i).comp u).codRestrict (j).range
    (fun q ↦ (S.realCompactInclusion_range_iff (u q)).mp ⟨q, rfl⟩))

/-- The compact and parabolic inclusions give the same ambient real point. -/
theorem SplitFlagSmoothScheme.compactParabolicInclusion_apply (q : WithConv (C →ₐ[ℝ] ℝ)) :
    j (S.compactParabolicInclusion q) = i (u q) :=
  congrArg Subtype.val ((flagParabolicRangeEquiv S).apply_symm_apply
    ⟨i (u q), (S.realCompactInclusion_range_iff (u q)).mp ⟨q, rfl⟩⟩)


/-- Real evaluation on the rational stabilizer gives the defining matrix
of its canonical point in the real parabolic. -/
theorem SplitFlagSmoothScheme.compactParabolicInclusion_matrix (q : WithConv (C →ₐ[ℝ] ℝ)) :
    (lemma47SplitCompactPointsEquiv c (complexPoint C q.ofConv)).val =
      (S.parabolicRealEquiv (S.compactParabolicInclusion q)).val.val.map realToComplex := by
  change _ = (M (j (S.compactParabolicInclusion q))).val.map realToComplex
  rw [S.compactParabolicInclusion_apply]
  exact splitCompactInclusion_matrix q

end ClassicalFPP.SectionFour


