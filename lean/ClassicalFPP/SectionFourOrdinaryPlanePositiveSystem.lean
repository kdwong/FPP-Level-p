import ClassicalFPP.OrdinaryInductionHalfDensity
import ClassicalFPP.SectionFourCentralCommonRootWords
import ClassicalFPP.SectionFourCentralOrdinaryCompactAxisBlocks
import ClassicalFPP.SectionFourCentralOrdinaryInductionGeometry

/-! The roots of the ordinary Levi in the common Cartan of Lemma 4.4. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The first of the two original coordinate axes on a paired plane. -/
def centralOrdinaryPlaneAxis {n s : ℕ} (hs : 2 * s ≤ n) (q : Fin s) : Fin n :=
  Fin.castLE (by omega) q

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation:max "a" i:arg => centralOrdinaryPlaneAxis hs i

theorem centralOrdinaryPlaneAxis_rev_not_lt (q : Fin s) : ¬ (a q).rev.val < s := by
  simp only [centralOrdinaryPlaneAxis, Fin.val_rev, Fin.val_castLE]
  omega

/-- Coordinates of the fixed split grading, before choosing the ordinary
chamber compatible with a continuous parameter. -/
theorem centralOrdinary_splitGrading_coordinates (i : Fin n) :
    z (G).splitGrading i = (centralRegularSplitCoefficient s hs i : ℂ) := by
  rw [centralCommonCartanCoordinates_apply]
  change (centralCommonCoordinates s hs (centralRegularComplexSplit s hs)).val (.inl i) (.inl i) = _
  rw [centralRegularComplexSplit, centralRegularRealSplit, centralCommonCoordinates_realSplit,
    Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
  rfl

private theorem distinct_axes_in_same_fiber (i k : Fin n) (hne : i ≠ k)
    (haxis : centralSplitAxis s hs i = centralSplitAxis s hs k) :
    ∃ q : Fin s, (i = (a q) ∧ k = (a q).rev) ∨ (i = (a q).rev ∧ k = (a q)) := by
  let q := centralSplitAxis s hs i
  have hi := (centralSplitAxis_eq_iff s hs q i).mp rfl
  have hk := (centralSplitAxis_eq_iff s hs q k).mp haxis.symm
  rcases hi with hi | ⟨hi', hi⟩ <;> rcases hk with hk | ⟨hk', hk⟩
  · exact (hne (hi.trans hk.symm)).elim
  · exact ⟨⟨q.val, hk'⟩, Or.inl ⟨hi, hk⟩⟩
  · exact ⟨⟨q.val, hi'⟩, Or.inr ⟨hi, hk⟩⟩
  · exact (hne (hi.trans hk.symm)).elim

/-- The roots of the ordinary Levi in the chosen chamber are exactly among
the two orientations of the coordinate difference on each paired plane. -/
theorem centralOrdinaryZeroRoot_plane_coordinates
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (β : (h).root) (hβ : (β.1 J.ordinaryGrading).re = 0) :
    ∃ q : Fin s, (∀ H : h, β.1 H = z H (a q) - z H (a q).rev) ∨
      (∀ H : h, β.1 H = z H (a q).rev - z H (a q)) := by
  obtain ⟨v, hv, he⟩ := centralCommon_root_integerWord s hs β
  obtain ⟨⟨p, k⟩, hpk, rfl⟩ := Finset.mem_image.mp hv
  have hne := (Finset.mem_offDiag.mp hpk).2.2
  have he' (H : h) : β.1 H = nativeSignedDiagonal (z H) p - nativeSignedDiagonal (z H) k :=
    (he H).trans (integerCoordinateFunctional_root z p k H)
  have hsign (p : Fin n ⊕ Fin n) :
      (nativeSignedDiagonal (z (G).splitGrading) p).re = centralRegularSplitWeights s hs p := by
    cases p <;> simp [nativeSignedDiagonal,
      centralOrdinary_splitGrading_coordinates hs hpos η hη hlen hform, centralRegularSplitWeights]
  have hz₀ := (J.ordinaryGrading_root_re_eq_zero_iff β).mp hβ
  have hz := (congrArg Complex.re (he' (G).splitGrading)).symm.trans hz₀
  rw [Complex.sub_re, hsign, hsign, sub_eq_zero] at hz
  have hblock := (centralRegularSplitWeights_eq_iff_sameBlock s hs p k).mp hz
  rcases p with p | p <;> rcases k with k | k
  · obtain ⟨q, hq | hq⟩ := distinct_axes_in_same_fiber hs p k
      (fun e ↦ hne (congrArg Sum.inl e)) hblock
    · exact ⟨q, Or.inl (fun H ↦ by simp [he', nativeSignedDiagonal, hq.1, hq.2])⟩
    · exact ⟨q, Or.inr (fun H ↦ by simp [he', nativeSignedDiagonal, hq.1, hq.2])⟩
  · exact False.elim hblock
  · exact False.elim hblock
  · obtain ⟨q, hq | hq⟩ := distinct_axes_in_same_fiber hs p k
      (fun e ↦ hne (congrArg Sum.inr e)) hblock
    · exact ⟨q, Or.inr (fun H ↦ by simp [he', nativeSignedDiagonal, hq.1, hq.2]; ring)⟩
    · exact ⟨q, Or.inl (fun H ↦ by simp [he', nativeSignedDiagonal, hq.1, hq.2]; ring)⟩

end ClassicalFPP.SectionFour
