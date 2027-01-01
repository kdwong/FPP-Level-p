import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalJoint
import AlgebraicFPP.IntegralTerminalGrade

/-! Reversing the last axis leaves the type D parabolic unchanged. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices

variable {R : IntegralDatum} (F : SplitMatrices P R.blockNumber J)
local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)

private theorem flag_le {a b : Grade R.blockNumber}
    (h : F.BlockCone (R := R) (R.determinantParameter b.val) a b) :
    nonnegativeAdjointSubalgebra (F.H a.val) ≤ nonnegativeAdjointSubalgebra (F.H b.val) := by
  intro X hX
  rw [(F.axes a.val).mem_iff F.faithful] at hX
  rw [(F.axes b.val).mem_iff F.faithful]
  intro i j hij
  rcases lt_or_gt_of_ne ((grade_injective a).ne (fun e ↦ hij.ne (congrArg (eigenvalue b.val) e))) with ha|ha
  · exact hX i j ha
  by_contra hne
  let β := fun z ↦ eigenvalue z i - eigenvalue z j
  have hb : F.Joint β := F.joint_of_entry hne
  have h₁ : 0 < β a.val := sub_pos.mpr ha
  have h₂ : β b.val < 0 := sub_neg.mpr hij
  have hc := h β hb h₁ h₂
  rw [hb.determinant_coroot, Complex.ofReal_re] at hc
  exact (mul_neg_of_pos_of_neg (div_pos (by norm_num) (hb.weighted_positive h₁)) h₂).not_ge hc

/-- For equal rows no restricted root is supported on just the
terminal axis. Thus neither orientation changes the parabolic. -/
theorem turnLast_flag
    (habs : ∀ a b : Grade R.blockNumber, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.BlockCone (R := R) η b a)
    (a : Grade R.blockNumber) (k : Fin R.blockNumber)
    (hy : ∀ i, 0 < a.val i) (hm : ∀ i, a.val k ≤ a.val i) :
    nonnegativeAdjointSubalgebra (F.H (turnLast a k).val) =
      nonnegativeAdjointSubalgebra (F.H a.val) := by
  obtain ⟨hw,hs⟩ := turnLast_adjacent a k hy hm
  have hw' : Adjacent (turnLast a k) a := fun p q r s h₁ h₂ t ↦
    or_comm.trans ((hw q p s r ⟨h₁.2,h₁.1⟩ ⟨h₂.2,h₂.1⟩ t).trans or_comm)
  exact le_antisymm (F.flag_le (habs _ _ hw _ _ hs rfl _))
    (F.flag_le (habs _ _ hw' (.inl k) (.inr k) ⟨hs.2,hs.1⟩ rfl _))

#print axioms turnLast_flag
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
