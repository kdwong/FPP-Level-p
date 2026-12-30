import ClassicalFPP.ComplexRankOneRows

/-! Divergence of the compact correction. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

theorem circle_derivative (Y : g) :
    L.defect ⁅L.circle,Y⁆ = B E Y + B F Y := by
  have hh : ⁅L.circle,H⁆ = 0 := by rw [circle,smul_lie,lie_self,smul_zero]
  rw [defect,L.invariant,← lie_skew L.axialRoot,axialRoot,LieRing.lie_add,hh,zero_add,
    lie_sub,L.circle_e,L.circle_f,map_neg,map_sub,LinearMap.neg_apply,LinearMap.sub_apply,
    map_neg,LinearMap.neg_apply]
  ring

theorem transverse_derivative (Y : g) (i : ι) :
    L.downDefect i ⁅P i,Y⁆ + L.upDefect i ⁅Q i,Y⁆ = B E Y + B F Y := by
  rw [downDefect,upDefect,L.invariant,L.invariant,upperRoot,lowerRoot,add_lie,sub_lie,
    ← lie_skew (L.fp i) (P i),L.down_fp,← lie_skew (L.ep i) (Q i),L.up_ep,
    ← lie_skew (Q i) (P i),neg_neg]
  simp only [map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply]
  ring

variable [Fintype ι]

theorem divergence (Y : g) :
    ∑ j, L.coefficient j ⁅L.rotation j,Y⁆ =
      ((Fintype.card ι:ℂ)+1) * (B E Y + B F Y) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  change L.defect ⁅L.circle,Y⁆ +
    (∑ i, (L.downDefect i ⁅P i,Y⁆ + L.upDefect i ⁅Q i,Y⁆)) = _
  simp only [L.circle_derivative,L.transverse_derivative,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

/-- A compact character which has weight $t$ on the circle and
annihilates the transverse root spaces. -/
theorem character_sum (Y : g) (ω : Directions ι → ℂ) (t : ℂ) (ht : ω none = t)
    (hd : ∀ i, ω (some (.inl i)) = 0) (hu : ∀ i, ω (some (.inr i)) = 0) :
    ∑ j, L.coefficient j Y * ω j = t * L.defect Y := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [ht,hd,hu,mul_zero,Finset.sum_const_zero,add_zero]
  exact mul_comm _ _

theorem derivative_sum (X Y Z : g) :
    ∑ j, L.coefficient j Y * B ⁅L.rotation j,Z⁆ X = B ⁅L.correction Y,Z⁆ X := by
  simp only [L.correction_apply,sum_lie,smul_lie,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

end ComplexRankOne
end ClassicalFPP
