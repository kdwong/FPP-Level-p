import ClassicalFPP.SectionFourLemma47LieFibres
import ClassicalFPP.SectionFourLemma47CompactKernel

/-! The split determinant differentials vanish on the compact tangent. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (d : Fin n → ℝ)
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "G" => lemma47SplitAmbientPair d
local notation "e" => symplecticComplexification (I := Fin n)

private theorem splitCompact_tangent_skew (D : AlgebraicGroupLieAlgebra ℂ B) :
    -((e) ((G).inclusion D)).val.transpose = ((e) ((G).inclusion D)).val := by
  let D₀ := coordinateTangentMap (lemma47SplitCompactComplexRestriction d) D
  have h : (e) ((G).inclusion D) = compactDefiningSymplecticLieHom n D₀ :=
    (e).apply_symm_apply _
  exact (compactDefiningSymplecticLieHom_mem_range_iff n _).mp ⟨D₀, h.symm⟩

/-- Each general linear block trace vanishes on the differentiated
compact subgroup. -/
theorem lemma47SplitFibreTrace_compact_tangent (a : ℝ) (D : AlgebraicGroupLieAlgebra ℂ B) :
    lemma47SplitFibreTrace d a
      ⟨(G).inclusion D, lemma47SplitAmbientPair_inclusion_mem_levi d D⟩ = 0 := by
  let M := ((e) ((G).inclusion D)).val
  have hM : -M.transpose = M := splitCompact_tangent_skew d D
  change (∑ i : lemma47SplitFibre d a, M i.val i.val) = 0
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
    X i.val i.val) hM
  change -M i.val i.val = M i.val i.val at h
  linear_combination -(1 / 2 : ℂ) * h

end ClassicalFPP.SectionFour
