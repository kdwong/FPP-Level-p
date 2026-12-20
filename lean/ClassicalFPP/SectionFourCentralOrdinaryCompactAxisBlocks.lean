import ClassicalFPP.SectionFourCentralOrdinaryCompactBlockSupport

/-! The regular split eigenspaces are precisely the signed paired-axis blocks. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- Two symplectic coordinates belong to the same regular split block if
they have the same sign and the same split axis. -/
def centralRegularSplitSameBlock : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | Sum.inl i, Sum.inl j => centralSplitAxis s hs i = centralSplitAxis s hs j
  | Sum.inr i, Sum.inr j => centralSplitAxis s hs i = centralSplitAxis s hs j
  | _, _ => False

theorem centralRegularSplitWeights_eq_iff_sameBlock (i j : Fin n ⊕ Fin n) :
    centralRegularSplitWeights s hs i = centralRegularSplitWeights s hs j ↔
      centralRegularSplitSameBlock s hs i j := by
  rcases i with i | i <;> rcases j with j | j
  · exact centralRegularSplitCoefficient_eq_iff s hs i j
  · constructor
    · intro h
      have hi := centralRegularSplitCoefficient_pos s hs i
      have hj := centralRegularSplitCoefficient_pos s hs j
      change centralRegularSplitCoefficient s hs i =
        -centralRegularSplitCoefficient s hs j at h
      linarith
    · intro h
      exact False.elim h
  · constructor
    · intro h
      have hi := centralRegularSplitCoefficient_pos s hs i
      have hj := centralRegularSplitCoefficient_pos s hs j
      change -centralRegularSplitCoefficient s hs i =
        centralRegularSplitCoefficient s hs j at h
      linarith
    · intro h
      exact False.elim h
  · change -centralRegularSplitCoefficient s hs i =
        -centralRegularSplitCoefficient s hs j ↔
      centralSplitAxis s hs i = centralSplitAxis s hs j
    rw [neg_inj]
    exact centralRegularSplitCoefficient_eq_iff s hs i j

/-- The generic matrix of the full compact ordinary Levi has no entries
between distinct signed paired-axis blocks in the mixed Cartan frame. -/
theorem centralOriginalOrdinaryCompact_axis_block_support
    (i j : Fin n ⊕ Fin n)
    (hij : ¬ centralRegularSplitSameBlock s hs i j) :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C) i j = 0 := by
  exact centralOriginalOrdinaryCompact_generic_block_support s hs i j
    (fun h => hij ((centralRegularSplitWeights_eq_iff_sameBlock s hs i j).mp h))

end ClassicalFPP.SectionFour
