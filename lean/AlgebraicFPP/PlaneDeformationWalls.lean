import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDeformationOrder
import ClassicalFPP.SectionSevenPlaneFactors

/-! Local parameters for the moving two-planes. A difference crossing
between distinct slopes is either a sorting transposition or a
complementary exchange. In the sorting case both exponents are
positive, so this transposition does not meet the zero block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionSeven
variable {r m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h v u : ℝ}
  {i j k : Fin r} {D : LocalOperator}

theorem ExchangeParameter.symm (e : ExchangeParameter l x h v i k u) :
    ExchangeParameter l x h v k i u := by
  cases e with
  | left a b eq => exact .right b a eq
  | right a b eq => exact .left b a eq
  | both a b => rw [add_comm (x i + v)]; exact .both b a

namespace SignedOrder

local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin r)
local notation "I" => moving l x h

/-- The local compact restriction before deciding which plane moves.
The two axes may be presented in either order. -/
def PlaneWall (l : Fin r → ℕ) (j : Fin r) (y : Fin r → ℝ) (p q : Idx)
    (D : LocalOperator) (u : ℝ) : Prop :=
  (ax p ≠ ax q ∧ u = w y q - w y p ∧ ∃ A B,
    ExchangeBranch l j (ax p) (ax q) D A B ∨ ExchangeBranch l j (ax q) (ax p) D A B) ∨
  (ax p = ax q ∧ u = w y q ∧ ∃ z, EndBranch l j (ax q) D z)

private theorem slope_pair {S : Finset (Fin r)} (e : slope S i < slope S k) :
    i ∉ S ∧ k ∈ S := by
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S
  all_goals first | exact ⟨hi,hk⟩ | norm_num [slope,hi,hk] at e

private theorem slope_nonneg (S : Finset (Fin r)) (i : Fin r) : 0 ≤ slope S i := by
  unfold slope
  split <;> norm_num

/-- The increasing-slope crossings of distinct axes are exactly
of the three forms used in the estimate after (17). -/
theorem exchange_parameter {p q : Idx}
    (hs : w (slope I) p < w (slope I) q) (v : ℝ) :
    ExchangeParameter l x h v (ax p) (ax q) (w (move I x v) q - w (move I x v) p) := by
  rcases p with i|i <;> rcases q with k|k <;>
    simp only [weight_pos, weight_neg, Sum.elim, id] at hs ⊢
  · obtain ⟨hi,hk⟩ := slope_pair hs
    exact .right hi hk (.inl (by simp [move,hi,hk]))
  · linarith [slope_nonneg I i,slope_nonneg I k]
  · rw [sub_neg_eq_add]
    by_cases hi : i ∈ I
    · by_cases hk : k ∈ I
      · rw [add_comm]
        simp only [move, if_pos hi, if_pos hk]
        exact .both hi hk
      exact .left hi hk (.inr (by simp [move,hi,hk,add_comm]))
    have hk : k ∈ I := by
      by_contra hk
      simp [slope,hi,hk] at hs
    exact .right hi hk (.inr (by simp [move,hi,hk]))
  · obtain ⟨hk,hi⟩ := slope_pair (neg_lt_neg_iff.mp hs)
    exact .left hi hk (.inl (by simp [move,hi,hk]; abel))

theorem active_plane {p q : Idx}
    (hs : w (slope I) p < w (slope I) q)
    (hw : PlaneWall l j (move I x v) p q D u) :
    PlaneFactor l x h j v D u := by
  rcases hw with ⟨_,rfl,A,B,E|E⟩|⟨he,rfl,z,E⟩
  · exact .exchange (exchange_parameter hs v) E
  · exact .exchange (exchange_parameter hs v).symm E
  rcases p with i|i <;> rcases q with k|k <;>
    simp only [weight_pos, weight_neg, Sum.elim, id] at hs he E ⊢ <;> subst k
  · exact (lt_irrefl _ hs).elim
  · linarith [slope_nonneg I i]
  · have hi : i ∈ I := by
      by_contra hi
      simp [slope,hi] at hs
    rw [move,if_pos hi]
    exact .short hi E
  · exact (lt_irrefl _ hs).elim

/-- The two orders differ only at moving–fixed inversions. This test
permits equality and is independent of any separation between distinct
ties. -/
theorem sorting_pair (P : Planes m l x h) (hv : 0 ≤ v) {p q : Idx}
    (hs : w (slope I) q < w (slope I) p)
    (hy : w (move I x v) p ≤ w (move I x v) q) :
    ∃ i k, i ∉ I ∧ k ∈ I ∧ 0 < x k + v ∧ x k + v ≤ x i ∧ l k < l i ∧
      (ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) ∧
      w (move I x v) q - w (move I x v) p = x i - (x k + v) := by
  rcases p with i|i <;> rcases q with k|k <;>
    simp only [weight_pos, weight_neg, Sum.elim, id] at hs hy ⊢
  · obtain ⟨hk,hi⟩ := slope_pair hs
    simp only [move,if_pos hi,if_neg hk,add_zero] at hy ⊢
    exact ⟨k,i,hk,hi,P.moving_nonzero hi hv,hy,P.inversion hi hk hv hy,Or.inr ⟨rfl,rfl⟩,rfl⟩
  · have hn (a) : 0 ≤ move I x v a := by
      apply add_nonneg (P.nonneg a)
      split <;> linarith
    by_cases hi : i ∈ I
    · rw [show move I x v i = x i + v by simp [move,hi]] at hy
      linarith [P.moving_nonzero hi hv, hn k]
    have hk : k ∈ I := by
      by_contra hk
      simp [slope,hi,hk] at hs
    rw [show move I x v k = x k + v by simp [move,hk]] at hy
    linarith [P.moving_nonzero hk hv, hn i]
  · linarith [slope_nonneg I i,slope_nonneg I k]
  obtain ⟨hi,hk⟩ := slope_pair (neg_lt_neg_iff.mp hs)
  simp only [move,if_pos hk,if_neg hi,add_zero,neg_le_neg_iff] at hy ⊢
  exact ⟨i,k,hi,hk,P.moving_nonzero hk hv,hy,P.inversion hk hi hv hy,Or.inl ⟨rfl,rfl⟩,by abel⟩

private theorem exchange_le {A B : ℤ} (E : ExchangeBranch l j i k D A B) :
    l k ≤ l i := E.occurs.elim (fun h ↦ h.ordered) (fun h ↦ h.ordered)

theorem sorting_plane (P : Planes m l x h) (hv : 0 ≤ v) {p q : Idx}
    (hs : w (slope I) q < w (slope I) p)
    (hy : w (move I x v) p ≤ w (move I x v) q)
    (hw : PlaneWall l j (move I x v) p q D u) :
    Inversion l x h j v D u := by
  obtain ⟨i,k,hi,hk,_,he,hdeg,hor,hpar⟩ := sorting_pair P hv hs hy
  have ne : i ≠ k := fun e ↦ hi (e.symm ▸ hk)
  rcases hw with ⟨_,hu,A,B,hE⟩|⟨eq,_⟩
  · have E : ExchangeBranch l j i k D A B := by
      rcases hor with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> rw [hp,hq] at hE
      · exact hE.resolve_right (fun a ↦ hdeg.not_ge (exchange_le a))
      exact hE.resolve_left (fun a ↦ hdeg.not_ge (exchange_le a))
    exact ⟨i,k,A,B,hi,hk,he,.inr (hu.trans hpar),E.occurs,E.lowest⟩
  rcases hor with ⟨hp,hq⟩|⟨hp,hq⟩ <;> rw [hp,hq] at eq
  · exact (ne eq).elim
  exact (ne eq.symm).elim

end SignedOrder
end ClassicalFPP.SectionSeven
