import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMotion
import AlgebraicFPP.SpinActiveWalls
import ClassicalFPP.SectionSixLocalWall

/-! The rank-one parameters of the moving roots on the block diagonal. -/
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

namespace Wall

def root (z : V → ℝ) : R.Wall I → ℝ
  | .sum i j _ _ _ => z (b (.inl i)) + z (b (.inl j))
  | .line i j _ _ plus =>
    if plus then z (b (.inl i)) + z (b (.inl j)) else z (b (.inl i)) - z (b (.inl j))
  | .plane i a _ plus =>
    if plus then z (b (.inl i)) + z (b (.inr a)) else z (b (.inl i)) - z (b (.inr a))
  | .sphere i _ _ => z (b (.inl i))

theorem root_at (W : R.Wall I) (v : ℝ) :
    W.root (move (J) R.exponents v) = W.parameter v := by
  cases W <;> simp only [root,parameter,move,lineAt,exponents_line,exponents_plane,
    moving_line,static_plane,if_false,add_zero]

theorem fixed_difference {i j : V} (hi : i ∈ (J)) (hj : j ∉ (J)) :
    ∃ W : R.Wall I, ∀ z, W.root z = z i - z j := by
  obtain ⟨l,hl,rfl⟩ := moving_iff.mp hi
  obtain ⟨k|a,rfl⟩ := R.slot.surjective j
  · exact ⟨.line l k hl (mt (moving_line k).mpr hj) false,fun _ ↦ rfl⟩
  · exact ⟨.plane l a hl false,fun _ ↦ rfl⟩

theorem mixed_sum {i j : V} (hi : i ∈ (J)) (hne : i ≠ j) :
    ∃ W : R.Wall I, ∀ z, W.root z = z i + z j := by
  obtain ⟨l,hl,rfl⟩ := moving_iff.mp hi
  obtain ⟨k|a,rfl⟩ := R.slot.surjective j
  · by_cases hk : k ∈ I
    · exact ⟨.sum l k hl hk (fun h ↦ hne (congrArg (fun n ↦ b (.inl n)) h)),fun _ ↦ rfl⟩
    · exact ⟨.line l k hl hk true,fun _ ↦ rfl⟩
  · exact ⟨.plane l a hl true,fun _ ↦ rfl⟩

#print axioms root_at
#print axioms mixed_sum
end Wall
end ClassicalFPP.SectionSix.IntegralDatum
