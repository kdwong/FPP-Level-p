import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourLemma47Reciprocity

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (x y : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation "p" => lemma47OriginalSplitParabolicLie n x
local notation "l" => lemma47OriginalSplitLeviLie n y
local notation "L" => lemma47SplitLeviPair y
local notation "F" => symplecticComplexification (I := Fin n)

/-- The fine parabolic inside the coarser Levi and the tangent of the
actual compact stabilizer span the coarser Levi. This follows by
projecting the ambient parabolic and compact decomposition to the
degree-zero summand of the coarser grading. -/
theorem lemma47Split_relative_compact_span :
    ((p).comap (l).incl).toSubmodule ⊔ (L).inclusion.range.toSubmodule = ⊤ := by
  classical
  let Q (X : sp) := lemma47MatrixSplitComponent y 0 X
  have hQ (X : sp) (i j : Ax) : (Q X).val i j = if w y i = w y j then X.val i j else 0 := by
    simp only [Q, lemma47MatrixSplitComponent_apply, sub_eq_zero]
  have hLevi (X : sp) : Q X ∈ lemma47SplitLeviMatrixLie (S := ℂ) y := by
    apply (mem_lemma47SplitLeviMatrixLie y (Q X)).mpr
    intro i j h
    rw [hQ, if_neg h]
  apply top_unique
  intro X _
  obtain ⟨Y, Z, hY, hZ, hadd⟩ := lemma47_parabolic_compact_matrix_span x (F X.val)
  have hpar : Q Y ∈ lemma47SplitParabolicMatrixLie (S := ℂ) x := by
    intro i j hij
    simp only [hQ, hY hij, ite_self]
  have hcompact : (Q Z).val.transpose = -(Q Z).val := by
    ext i j
    change (Q Z).val j i = -(Q Z).val i j
    rw [hQ, hQ]
    have h := congrArg (fun M : Matrix Ax Ax ℂ ↦ M i j) hZ
    change Z.val j i = -Z.val i j at h
    by_cases hij : w y i = w y j
    · rw [if_pos hij.symm, if_pos hij]
      exact h
    · rw [if_neg (Ne.symm hij), if_neg hij, neg_zero]
  let Y₀ : l := ⟨(F).symm (Q Y), by
    change F ((F).symm (Q Y)) ∈ lemma47SplitLeviMatrixLie (S := ℂ) y
    rw [(F).apply_symm_apply]
    exact hLevi Y⟩
  let Z₀ : l := ⟨(F).symm (Q Z), by
    change F ((F).symm (Q Z)) ∈ lemma47SplitLeviMatrixLie (S := ℂ) y
    rw [(F).apply_symm_apply]
    exact hLevi Z⟩
  have hY₀ : Y₀ ∈ (p).comap (l).incl := by
    change F ((F).symm (Q Y)) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) x
    rwa [(F).apply_symm_apply]
  have hZ₀ : Z₀ ∈ (L).inclusion.range := by
    have hskew : -(Q Z).val.transpose = (Q Z).val := by rw [hcompact, neg_neg]
    obtain ⟨D, hD⟩ := (compactDefiningSymplecticLieHom_mem_range_iff n (Q Z)).mpr hskew
    have hc : Z₀.val ∈ (originalSymplecticCartanPair n).pairCoordinates.inclusion.range := by
      exact ⟨D, congrArg (F).symm hD⟩
    have hrel : Z₀.val ∈ (lemma47SplitAmbientPair y).inclusion.range := by
      rw [lemma47SplitCompactTangent_range]
      exact ⟨hc, lemma47OriginalSplitLevi_le_parabolic n y Z₀.property⟩
    obtain ⟨E, hE⟩ := hrel
    exact ⟨E, Subtype.ext hE⟩
  refine Submodule.mem_sup.mpr ⟨Y₀, hY₀, Z₀, hZ₀, ?_⟩
  apply Subtype.ext
  apply (F).injective
  change F ((F).symm (Q Y) + (F).symm (Q Z)) = F X.val
  rw [map_add, (F).apply_symm_apply, (F).apply_symm_apply]
  apply Subtype.ext
  ext i j
  change (Q Y).val i j + (Q Z).val i j = (F X.val).val i j
  rw [hQ, hQ]
  by_cases hij : w y i = w y j
  · simp only [hij, if_true]
    exact congrArg (fun U : sp ↦ U.val i j) hadd
  · simp only [hij, if_false, add_zero]
    exact ((mem_lemma47SplitLeviMatrixLie y (F X.val)).mp X.property i j hij).symm

end ClassicalFPP.SectionFour
