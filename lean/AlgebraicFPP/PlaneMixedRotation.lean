import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMixedFrame
import AlgebraicFPP.OrthogonalCompactReality
import AlgebraicFPP.PlaneSignatureReal
import AlgebraicFPP.PlanePrefixDirection

/-! The signed infinitesimal rotations for the two rows of a mixed signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "L" => CompactRowIndex (Fin 0) (Fin r)
local notation "R" => CompactRowIndex (Fin 1) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)

def unitTurn (a : Bool) : ℝ := if a then -1 else 1
local notation "M" => signatureRotationMatrix (Fin 0) (Fin r) (Fin 1) (Fin b)

theorem compact_turn (i : Fin r) :
    ((M) (Pi.single i (unitTurn (o.top.flip i)))
      (Pi.single (Fin.castLE fit i) (unitTurn (o.bottom.flip (Fin.castLE fit i))))).map
      (algebraMap ℝ ℂ) = (pairedRows fit o).circle i := by
  ext a b
  rcases a with (a|a|a)|(a|a|a) <;> rcases b with (b|b|b)|(b|b|b) <;>
    simp [PairedLines.circle, pairedRows, pairedTop, pairedBottom, signedRowAxis, skewUnit,
      single_apply, signatureRotationMatrix, compactRowRotation, compactPairRotation,
      map_apply,unitTurn,Matrix.diagonal_apply,Pi.single_apply] <;>
    try simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one]
  all_goals grind

#print axioms compact_turn
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
