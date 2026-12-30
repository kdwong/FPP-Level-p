import AlgebraicFPP.CoinductionEvaluationOnto
import AlgebraicFPP.MatrixGradingKernel
import AlgebraicFPP.NegativeMatrixOpposite
import AlgebraicFPP.UnitaryInflatedHeight
import AlgebraicFPP.UnitaryBlockConnected

/-! Evaluation at the enveloping unit on a normalized unitary block. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

open RationalCoinduction NegativeMatrixEntries

theorem block_eq_of_height {i j : Fin (p+q)} (h : blockHeight d i = blockHeight d j) :
    d.coordinateBlock i = d.coordinateBlock j := by
  apply le_antisymm
  · exact le_of_not_gt (fun e ↦ (ne_of_gt ((height_le (d := d) j i).mpr e)) h)
  exact le_of_not_gt (fun e ↦ (ne_of_lt ((height_le (d := d) i j).mpr e)) h)

/-- Evaluation is onto without a sign condition on the inducing
parameter. It suffices that the grading acts by the block scalar. -/
theorem normalized_evaluation_onto
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hz : Q.HasHeightScalar Z) (hu : Q.IsNormalizedInflation Z U) :
    Function.Surjective (inducingEvaluation (P := Q.ambientPair) Q.parabolic U
      Q.ambientPairPresentation.preservesBracket) := by
  obtain ⟨a,ha,hs⟩ := Q.inflated_height Z U hz hu
  have hp (x : g) :
      x ∈ Q.parabolic ↔ ∀ i j, blockHeight d i < blockHeight d j → C.lie x i j = 0 := by
    simp only [height_le]
    exact Q.parabolic_entries x
  have hl (x : g) (hx : x ∈ Q.levi) (i j : I)
      (he : blockHeight d i ≠ blockHeight d j) : C.lie x i j = 0 := by
    apply (Q.levi_entries x).mp hx i j
    intro h
    exact he (congrArg (fun k : Fin d.length ↦ (k.val : ℝ)) h)
  have hg : C.lie a.grading.val = heightMatrix d :=
    (congrArg C.lie a.compact.symm).trans ha
  apply inducingEvaluation_onto (L := Q.leviPair) Q.connected Q.parabolic_inclusion.1
    Q.levi_inclusion.1 (opposite_compl C.lie (blockHeight d) Q.parabolic hp)
    Q.projection Q.levi_le Q.projection_levi
    (normalizes_opposite C.lie (blockHeight d) Q.levi hl) U
  intro x
  refine equal_action_of_grading C.lie (blockHeight d) hp a.grading hg U.action hs _ _ ?_
  intro i j hij
  change C.lie (Q.projection x).val i j = C.lie x.val i j
  rw [Q.projection_entries,if_pos (block_eq_of_height hij)]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
