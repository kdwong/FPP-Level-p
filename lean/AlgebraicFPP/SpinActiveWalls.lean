import SharedGK.Modules.Basic
import AlgebraicFPP.SpinSlopeOrder
import AlgebraicFPP.SpinRayFactors

/-! Rank-one parameters of the complementary roots in Lemma 7.1. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "Idx" => Fin c ⊕ Fin c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin c)

open Axes Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (τ : CompactType A)

/-- The two possible root lengths at a single wall. A reversal on one
axis in type D is only a change of coordinates. -/
def WallBranch (u : Fin c → ℝ) (p q : Idx) (D : LocalOperator) (r : ℝ) : Prop :=
  (ax p ≠ ax q ∧ ExchangeCircle U τ D ∧ r = w u q - w u p) ∨
  (ax p = ax q ∧ 0 < d ∧ ShortCircle U τ D ∧ r = w u q)

private theorem slope_lt {i j : Fin c} (h : slope I i < slope I j) :
    j ∈ I ∧ i ∉ I := by
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  all_goals first | exact ⟨hj, hi⟩ | norm_num [slope, hi, hj] at h

private theorem slope_ge (I : Finset (Fin c)) (i) : 0 ≤ slope I i := by
  unfold slope
  split <;> norm_num

theorem wall_projected (x : Fin c → ℝ) (I : Finset (Fin c)) (v : ℝ)
    (p q : Idx) (hpq : w (slope I) p < w (slope I) q)
    (D : LocalOperator) (r : ℝ) (h : WallBranch U τ (move I x v) p q D r) :
    ProjectedLineFactor U τ d x I v D r := by
  rcases p with i|i <;> rcases q with j|j <;>
    simp only [WallBranch,weight_pos,weight_neg,Sum.elim,id] at hpq h
  · obtain ⟨hj,hi⟩ := slope_lt hpq
    rcases h with ⟨_,hc,rfl⟩|⟨he,_⟩
    · exact .mixed hj hi hc (Or.inl rfl)
    · exact False.elim (hi (he.symm ▸ hj))
  · linarith [slope_ge I i,slope_ge I j]
  · rcases h with ⟨hne,hc,rfl⟩|⟨he,hd,hc,rfl⟩
    · rw [sub_neg_eq_add]
      by_cases hi : i ∈ I
      · by_cases hj : j ∈ I
        · exact .sum hj hi (Ne.symm hne) hc
        · exact .mixed hi hj hc (Or.inr (add_comm _ _))
      · have hj : j ∈ I := by
          by_contra hj
          simp [slope,hi,hj] at hpq
        exact .mixed hj hi hc (Or.inr rfl)
    · subst i
      have hj : j ∈ I := by
        by_contra hj
        simp [slope,hj] at hpq
      exact .short hj hd hc
  · obtain ⟨hi,hj⟩ := slope_lt (neg_lt_neg_iff.mp hpq)
    rcases h with ⟨_,hc,rfl⟩|⟨he,_⟩
    · exact .mixed hi hj hc (Or.inl (by abel))
    · exact False.elim (hj (he ▸ hi))

theorem Active.forward {a b r : Grade c} (h : Active I a b) (hs : Refines r x I)
    (v : ℝ) (hv : 0 ≤ v) : Forward (move I x v) a b := by
  intro p q hc
  have hpq := h p q hc
  have ht : w r.val p < w r.val q := by
    rcases lt_trichotomy (w r.val p) (w r.val q) with hlt|he|hlt
    · exact hlt
    · exact False.elim (hpq.ne (congrArg (w (slope I)) (r.property he)))
    · exact False.elim (hpq.not_ge (hs.direction q p hlt))
  rw [weight_move,weight_move]
  exact add_le_add (hs.parameter p q ht) (mul_le_mul_of_nonneg_left hpq.le hv)

end ClassicalFPP.SectionSeven.SignedOrder
