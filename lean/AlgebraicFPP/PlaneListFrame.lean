import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExpandList

/-! The hyperbolic and simultaneous embeddings respect restriction to a list of planes. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PairedLines
open SectionSeven.PlaneTensor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r n : ℕ} (b : Fin n ↪ Fin r)
local notation "s" => Fin n × Bool
local notation "t" => Fin r × Bool
local notation "π₀" => positiveList b
local notation "U" => cols (π₀) 1


variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
    (S : Signed R Q 1)
local notation "e₀" => Function.Embedding.refl (Fin r)
local notation "P" => (S.onList (e₀)).pair
local notation "V" => (S.onList b).pair

theorem subcolumns (j : (t) ↪ J) :
    cols j 1 * (U) = cols ((π₀).trans j) 1 := by
  ext a i
  simp [Matrix.mul_apply,cols,mul_ite]

theorem list_first : (P).E * (U) = (V).E := subcolumns b R.u
theorem list_second : (P).T * (U) = (V).T := subcolumns b R.v

theorem list_frame (Y : Matrix (s) (s) ℂ) :
    (P).frame.gl (expandBlock b Y) = (V).frame.gl Y := by
  have h₁ : ((P).E + (P).T) * (U) = (V).E + (V).T := by
    rw [Matrix.add_mul,list_first,list_second]
  have h₂ : ((P).E - (P).T) * (U) = (V).E - (V).T := by
    rw [Matrix.sub_mul,list_first,list_second]
  rw [(P).formula,(V).formula,expand_transpose,←h₁,←h₂]
  simp only [expandBlock,transpose_mul,Matrix.mul_assoc]

theorem list_spread (Y : Matrix (s) (s) ℂ) :
    (P).spread (expandBlock b Y) = (V).spread Y := by
  rw [PairedFrame.spread,PairedFrame.spread,←list_first b S,←list_second b S]
  simp only [expandBlock,transpose_mul,Matrix.mul_assoc]

theorem list_along (Y : Matrix (s) (s) ℂ) :
    (P).along (extendBlock b Y) = (V).along Y := by
  change 1 + (P).spread (extendBlock b Y - 1) = 1 + (V).spread (Y - 1)
  rw [extendBlock,add_sub_cancel_left,list_spread]

#print axioms list_along
#print axioms list_frame
end ClassicalFPP.OrdinaryGrading.PairedLines
