import AlgebraicFPP.AngularDegrees
import AlgebraicFPP.AngularOrders

/-! Different positive degrees have different angular means. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace ClassicalFPP.SectionNine

variable {I J L : Type} [Fintype I] {a : I → L} {u : I → ℝ} {Λ t : J → ℝ}

theorem AngularLists.distinct_of_center {kind : L → FactorKind}
    (S : AngularLists a u kind Λ t)
    (hn : ∀ k, 0 ≤ (kind k).center)
    (hz : ∀ k, (kind k).center = 0 → kind k = .real ∨ kind k = .quaternionic)
    (hi : ∀ k l, 0 < (kind k).center → (kind k).center = (kind l).center → k = l) :
    S.data.DistinctDegrees := by
  constructor
  · intro k b he
    rw [S.factor_kind]
    apply hz
    cases b <;> simpa [Factor.mean,S.factor_kind] using he
  intro k l b d he hne
  simp only [Factor.mean,S.factor_kind] at he hne
  have hk := hn k.val
  have hl := hn l.val
  cases b <;> cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at he hne
  · exact ⟨Subtype.ext (hi _ _ (by by_contra! h; apply hne; linarith) (neg_injective he)), rfl⟩
  · exfalso
    apply hne
    linarith
  · exfalso
    apply hne
    linarith
  · exact ⟨Subtype.ext (hi _ _ (lt_of_le_of_ne hk (Ne.symm hne)) he), rfl⟩

variable {d : I → ℕ}

open TypeC Rows

theorem TypeC.quaternionic_distinct (S : AngularLists d u quaternionicKind Λ t) :
    S.data.DistinctDegrees := by
  apply S.distinct_of_center
  · intro k
    by_cases h : k = 0 <;> simp [quaternionicKind,h,FactorKind.center] <;> positivity
  · intro k hk
    by_cases h : k = 0
    · simp [quaternionicKind,h]
    simp [quaternionicKind,h,FactorKind.center] at hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  intro k l hp he
  have hk : k ≠ 0 := by
    rintro rfl
    simp [quaternionicKind,FactorKind.center] at hp
  have hl : l ≠ 0 := by
    rintro rfl
    rw [he] at hp
    simp [quaternionicKind,FactorKind.center] at hp
  simp [quaternionicKind,hk,hl,FactorKind.center] at he
  exact he

theorem Rows.real_distinct (S : AngularLists d u realKind Λ t) :
    S.data.DistinctDegrees := by
  have hpos (k : ℕ) (hk : 2 ≤ k) : 0 < (k : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  apply S.distinct_of_center
  · intro k
    by_cases h : 2 ≤ k
    · simpa only [realKind,if_pos h,FactorKind.center] using
        div_nonneg (hpos k h).le (show (0 : ℝ) ≤ 2 by norm_num)
    simp [realKind,h,FactorKind.center]
  · intro k he
    by_cases h : 2 ≤ k
    · simp only [realKind,if_pos h,FactorKind.center] at he
      linarith [hpos k h]
    simp [realKind,h]
  intro k l hp he
  have hk : 2 ≤ k := by
    by_contra h
    simp [realKind,h,FactorKind.center] at hp
  have hl : 2 ≤ l := by
    by_contra h
    rw [he] at hp
    simp [realKind,h,FactorKind.center] at hp
  simp [realKind,hk,hl,FactorKind.center] at he
  exact he

end ClassicalFPP.SectionNine
