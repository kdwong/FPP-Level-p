import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagWalls
import AlgebraicFPP.SpinActiveWalls
import ClassicalFPP.SectionSixLocalWall

/-! Every active crossing is one of the four transitions of Proposition 6.4, or a missing short root. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder


variable {R : IntegralDatum} {I : Finset (Fin R.f)}
local notation "V" => Fin R.blockNumber
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "b" => R.slot
local notation "J" => R.movingBlocks I

local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → V)

namespace Wall
def valueAt (p q : Ix) (z : V → ℝ) :=
  if ax p = ax q then w z q else w z q - w z p

private theorem lt_slope {i j : V} (h : SignedOrder.slope (J) i < SignedOrder.slope (J) j) :
    j ∈ (J) ∧ i ∉ (J) := by
  by_cases hi : i ∈ (J) <;> by_cases hj : j ∈ (J) <;> simp_all [SignedOrder.slope] <;> norm_num at h

theorem active (p q : Ix) (hs : w (SignedOrder.slope (J)) p < w (SignedOrder.slope (J)) q)
    (hd : ax p = ax q → 0 < R.d) :
    ∃ W : R.Wall I, ∀ z, W.root z = valueAt (R := R) p q z := by
  have h₀ (i : V) : 0 ≤ SignedOrder.slope (J) i := by unfold SignedOrder.slope; split <;> norm_num
  rcases p with i|i <;> rcases q with j|j <;>
    simp only [weight_pos,weight_neg,Sum.elim,id] at hs hd
  · obtain ⟨hj,hi⟩ := lt_slope hs
    have he : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    obtain ⟨W,hw⟩ := fixed_difference hj hi
    exact ⟨W,fun z ↦ by simp only [hw,valueAt,Sum.elim,id,he,if_false,weight_pos]⟩
  · linarith [h₀ i,h₀ j]
  · by_cases e : i = j
    · subst j
      have hi : i ∈ (J) := by by_contra h; simp [SignedOrder.slope,h] at hs
      obtain ⟨l,hl,rfl⟩ := moving_iff.mp hi
      exact ⟨.sphere l hl (hd rfl),fun z ↦ by simp only [root,valueAt,Sum.elim,id,if_true,weight_pos]⟩
    suffices ha : ∃ W : R.Wall I, ∀ z, W.root z = z j + z i by
      obtain ⟨W,hw⟩ := ha
      exact ⟨W,fun z ↦ by simp only [hw,valueAt,Sum.elim,id,e,if_false,weight_pos,weight_neg,sub_neg_eq_add]⟩
    by_cases hj : j ∈ (J)
    · exact mixed_sum hj (Ne.symm e)
    have hi : i ∈ (J) := by by_contra h; simp [SignedOrder.slope,h,hj] at hs
    obtain ⟨W,hw⟩ := mixed_sum hi e
    exact ⟨W,fun z ↦ (hw z).trans (add_comm _ _)⟩
  · obtain ⟨hi,hj⟩ := lt_slope (neg_lt_neg_iff.mp hs)
    have he : i ≠ j := fun h ↦ hj (h ▸ hi)
    obtain ⟨W,hw⟩ := fixed_difference hi hj
    refine ⟨W,fun z ↦ ?_⟩
    simp only [hw,valueAt,Sum.elim,id,he,if_false,weight_neg]
    abel

#print axioms active
end Wall
end ClassicalFPP.SectionSix.IntegralDatum
