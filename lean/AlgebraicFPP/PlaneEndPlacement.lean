import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndClifford

/-! Infinitesimal calculation at the end of a flag. The rotations
send the first coordinate of an oriented plane to the second. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd


variable {I : Type} {g : Type} [LieRing g] [LieAlgebra ℂ g] {D : Finset I}
    {H E : g} {K : I → I → g} {i j : I} {M N : I → g} {θ : ℂ}

structure Placement (D : Finset I) (H E : g) (K : I → I → g) (i j : I)
    (M N : I → g) : Prop where
  left : i ∈ D
  right : j ∈ D
  distinct : i ≠ j
  grade : H = M i + N j
  even₁ : ∀ a ∈ D, ⁅E,M a⁆ = N a
  even₂ : ∀ a ∈ D, ⁅E,N a⁆ = -M a
  odd₁ : ∀ a ∈ D, ∀ c ∈ D, a ≠ c → ∀ t ∈ D, ⁅K a c,M t⁆ = rotated M a c t
  odd₂ : ∀ a ∈ D, ∀ c ∈ D, a ≠ c → ∀ t ∈ D, ⁅K a c,N t⁆ = rotated N a c t
  first : ∀ a ∈ D, ∀ c ∈ D, a ≠ c → ⁅M a,M c⁆ = -K a c
  second : ∀ a ∈ D, ∀ c ∈ D, a ≠ c → ⁅N a,N c⁆ = -K a c
  cross : ∀ a ∈ D, ∀ c ∈ D, ⁅M a,N c⁆ = if a = c then -E else 0

variable (P : Placement D H E K i j M N)
namespace Placement
include P

theorem pair_pos :
    ⁅H,(M j - N i) + (E - K i j)⁆ = (2:ℂ) • ((M j - N i) + (E - K i j)) := by
  have hM : ⁅H,M j⁆ = E - K i j := by
    rw [P.grade,add_lie,P.first _ P.left _ P.right P.distinct,←lie_skew _ (M j),
      P.cross _ P.right _ P.right,if_pos rfl]; abel
  have hN : ⁅H,N i⁆ = -(E - K i j) := by
    rw [P.grade,add_lie,P.cross _ P.left _ P.left,if_pos rfl,←lie_skew _ (N i),
      P.second _ P.left _ P.right P.distinct]; abel
  have hE : ⁅H,E⁆ = M j - N i := by
    rw [←lie_skew _ E,P.grade,lie_add,P.even₁ _ P.left,P.even₂ _ P.right]; abel
  have hK : ⁅H,K i j⁆ = -(M j - N i) := by
    rw [←lie_skew _ (K i j),P.grade,lie_add,P.odd₁ _ P.left _ P.right P.distinct _ P.left,
      P.odd₂ _ P.left _ P.right P.distinct _ P.right]
    simp [rotated,P.distinct,P.distinct.symm,sub_eq_add_neg]
  rw [lie_add,lie_sub,lie_sub,hM,hN,hE,hK,two_smul];abel

theorem first_pos {a : I} (ha : a ∈ D) (hi : a ≠ i) (hj : a ≠ j) :
    ⁅H,M a - K i a⁆ = M a - K i a := by
  rw [lie_sub,P.grade,add_lie,P.first _ P.left _ ha hi.symm,←lie_skew _ (M a),
    P.cross _ ha _ P.right,if_neg hj,←lie_skew _ (K i a),lie_add,
    P.odd₁ _ P.left _ ha hi.symm _ P.left,P.odd₂ _ P.left _ ha hi.symm _ P.right]
  simp only [rotated,if_true,if_neg hi.symm,if_neg P.distinct.symm,if_neg hj.symm]
  abel

theorem second_pos {a : I} (ha : a ∈ D) (hi : a ≠ i) (hj : a ≠ j) :
    ⁅H,N a - K j a⁆ = N a - K j a := by
  rw [lie_sub,P.grade,add_lie,P.second _ P.right _ ha hj.symm,
    P.cross _ P.left _ ha,if_neg hi.symm,←lie_skew _ (K j a),lie_add,
    P.odd₁ _ P.right _ ha hj.symm _ P.left,P.odd₂ _ P.right _ ha hj.symm _ P.right]
  simp only [rotated,if_true,if_neg hi.symm,if_neg P.distinct,if_neg hj.symm]
  abel

end Placement
#print axioms Placement.pair_pos
end ClassicalFPP.SectionSeven.PlaneEnd
