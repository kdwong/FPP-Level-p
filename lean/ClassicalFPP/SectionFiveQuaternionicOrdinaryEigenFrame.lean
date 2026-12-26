import ClassicalFPP.PairedSplitEigenCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitCoordinates
import ClassicalFPP.SectionFiveQuaternionicSplitMatrixAction
import Mathlib.LinearAlgebra.Pi

/-! Prescribed eigencoordinates for the entire original quaternionic split family. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin s ⊕ Fin s
local notation "J" => Fin m ⊕ Fin m
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "V" => I → ℂ
local notation "Z" => J → ℂ

/-- The positive line, residual, and negative line coordinates of the
original defining space, before diagonalizing the split operator. -/
def quaternionicOrdinaryDefiningBlockCoordinates : (K → ℂ) ≃ₗ[ℂ] (V × Z × V) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (quaternionicOrdinarySplitIndices s m).symm).trans
    ((LinearEquiv.sumArrowLequivProdArrow (I ⊕ J) I ℂ ℂ).trans
      (((LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).prodCongr (LinearEquiv.refl ℂ V)).trans
        (LinearEquiv.prodAssoc ℂ V Z V)))

local notation "C" => quaternionicOrdinaryDefiningBlockCoordinates s m

theorem quaternionicOrdinaryDefiningBlockCoordinates_apply (v : K → ℂ) :
    (C) v =
      (Sum.elim (fun i ↦ v (.inl (.inl (i.castAdd m))))
        (fun i ↦ v (.inr (.inl (i.castAdd m)))),
       Sum.elim (fun j ↦ v (.inl (.inl (j.natAdd s))))
        (fun j ↦ v (.inr (.inl (j.natAdd s)))),
       Sum.elim (fun i ↦ v (.inl (.inr i))) (fun i ↦ v (.inr (.inr i)))) := by
  apply Prod.ext
  · ext (i | i) <;> rfl
  · refine Prod.ext ?_ ?_
    · ext (j | j) <;> rfl
    · ext (i | i) <;> rfl

/-- The fixed sign on the two complex coordinates of each quaternionic line. -/
def quaternionicOrdinaryLineSign : Module.End ℂ V where
  toFun v := Sum.elim (fun i ↦ v (.inl i)) (fun i ↦ -v (.inr i))
  map_add' v w := by ext (i | i) <;> simp [add_comm]
  map_smul' c v := by ext (i | i) <;> simp

theorem quaternionicOrdinaryLineSign_involutive (v : V) :
    quaternionicOrdinaryLineSign s (quaternionicOrdinaryLineSign s v) = v := by
  ext (i | i) <;> simp [quaternionicOrdinaryLineSign]

/-- Each real split parameter is repeated on its two positive defining coordinates. -/
def quaternionicOrdinarySplitWeight (d : Fin s → ℝ) : Module.End ℂ V where
  toFun v := Sum.elim (fun i ↦ (d i : ℂ) * v (.inl i))
    (fun i ↦ (d i : ℂ) * v (.inr i))
  map_add' v w := by ext (i | i) <;> simp [mul_add]
  map_smul' c v := by ext (i | i) <;> simp [mul_left_comm]

local notation "D" => quaternionicOrdinaryLineSign s
local notation "W" d => quaternionicOrdinarySplitWeight s d

theorem quaternionicOrdinaryDefiningBlockCoordinates_split_action
    (d : Fin s → ℝ) (v : K → ℂ) :
    (C) ((quaternionicResidualSplitElement s m d).val.val.mulVec v) =
      ((W d) ((D) ((C) v).2.2), (0 : Z), (D) ((W d) ((C) v).1)) := by
  simp only [quaternionicOrdinaryDefiningBlockCoordinates_apply]
  apply Prod.ext
  · ext (i | i) <;>
      simp [quaternionicOrdinarySplitWeight, quaternionicOrdinaryLineSign,
        quaternionicResidualSplitMatrix_upper_positive, quaternionicResidualSplitMatrix_lower_positive]
  · refine Prod.ext ?_ ?_
    · ext (i | i) <;>
        simp [quaternionicResidualSplitMatrix_upper_tail, quaternionicResidualSplitMatrix_lower_tail]
    · ext (i | i) <;>
        simp [quaternionicOrdinarySplitWeight, quaternionicOrdinaryLineSign,
          quaternionicResidualSplitMatrix_upper_negative, quaternionicResidualSplitMatrix_lower_negative]

/-- The full original defining space in positive, residual, and negative
split eigencoordinates. The positive coordinates restrict to the prescribed
two-dimensional coordinates on each original quaternionic line. -/
def quaternionicOrdinaryEigenCoordinates : (K → ℂ) ≃ₗ[ℂ] (V × Z × V) :=
  (C).trans (pairedSplitEigenCoordinates (D) (quaternionicOrdinaryLineSign_involutive s))

/-- Every member of the original real split family is diagonal in the
same prescribed frame, including all empty-rank cases. -/
theorem quaternionicOrdinaryEigenCoordinates_split_action
    (d : Fin s → ℝ) (v : K → ℂ) :
    let E := quaternionicOrdinaryEigenCoordinates s m
    E ((quaternionicResidualSplitElement s m d).val.val.mulVec v) =
      ((W d) (E v).1, (0 : Z), -(W d) (E v).2.2) := by
  intro E
  change pairedSplitEigenCoordinates (D) (quaternionicOrdinaryLineSign_involutive s)
    ((C) ((quaternionicResidualSplitElement s m d).val.val.mulVec v)) = _
  rw [quaternionicOrdinaryDefiningBlockCoordinates_split_action]
  exact pairedSplitEigenCoordinates_action (D) (W d)
    (quaternionicOrdinaryLineSign_involutive s) ((C) v)

end ClassicalFPP.SectionFive
