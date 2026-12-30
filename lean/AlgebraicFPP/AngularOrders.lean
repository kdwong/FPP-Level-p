import AlgebraicFPP.AngularLists
import ClassicalFPP.SectionNineParity

/-! Orders of the spherical factors in the real and quaternionic cases. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {n : ℕ} {μ : Fin n → ℕ} {J : Type} {Λ t : J → ℝ}

namespace TypeC

/-- The angular degree of a positive quaternionic entry is its
successor. The zero entry gives the quaternionic residual factor. -/
def quaternionicKind (k : ℕ) : FactorKind :=
  if k = 0 then .quaternionic else .complex ((k : ℝ) + 1)

theorem order_of_lists {u : Fin n → ℝ}
    (S : AngularLists μ u quaternionicKind Λ t) (k : Set.range μ) :
    HasOrder μ (S.data.factor k) := by
  have hc : TypeC.multiplicity μ k.val = (S.data.factor k).n + 1 := by
    simpa only [TypeC.multiplicity,Fintype.card_subtype] using S.order k
  by_cases h : k.val = 0
  · right
    refine ⟨?_,h ▸ hc⟩
    rw [S.factor_kind]
    simp [quaternionicKind,h]
  · left
    refine ⟨k.val,Nat.pos_of_ne_zero h,?_,hc⟩
    rw [S.factor_kind]
    simp [quaternionicKind,h]

end TypeC

namespace Rows
open TypeC

theorem multiplicity_eq_sub (μ : Fin n → ℕ) (k : ℕ) :
    TypeC.multiplicity μ k = column μ k - column μ (k+1) := by
  unfold TypeC.multiplicity column
  have h : (Finset.univ.filter fun i ↦ k + 1 ≤ μ i) ⊆
      (Finset.univ.filter fun i ↦ k ≤ μ i) :=
    by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_succ_le (Finset.mem_filter.mp hi).2⟩
  rw [← Finset.card_sdiff_of_subset h]
  congr 1
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

/-- Each plane of degree at least two uses one extra coordinate.
Deleting this many zeros leaves one entry per inducing summand. -/
def realDegrees (μ : Fin n → ℕ) (i : Fin (n - column μ 2)) : ℕ :=
  μ (Fin.castLE (Nat.sub_le n (column μ 2)) i)

theorem realDegrees_column (h : Admissible n μ) {k : ℕ} (hk : 0 < k) :
    column (realDegrees μ) k = column μ k := by
  have ha : Antitone (realDegrees μ) := fun _ _ hij ↦ h.1 hij
  have hm : column μ k ≤ column μ 1 := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans hk (Finset.mem_filter.mp hi).2⟩
  have he := h.2
  apply column_eq_of_below ha k _ (by omega)
  intro i
  exact (below_column h.1 k (Fin.castLE (Nat.sub_le n (column μ 2)) i)).symm

theorem realDegrees_even (h : Admissible n μ) :
    TypeC.multiplicity (realDegrees μ) 0 = evenCount μ := by
  have hz : column (realDegrees μ) 0 = n - column μ 2 := by
    rw [column,Finset.filter_true_of_mem (fun i _ ↦ Nat.zero_le _),Finset.card_univ,Fintype.card_fin]
  rw [multiplicity_eq_sub,hz,realDegrees_column h (k := 1) (by decide)]
  unfold evenCount
  omega

theorem realDegrees_odd (h : Admissible n μ) :
    TypeC.multiplicity (realDegrees μ) 1 = oddCount μ := by
  rw [multiplicity_eq_sub,realDegrees_column h (k := 1) (by decide),realDegrees_column h (k := 2) (by decide)]
  rfl

theorem realDegrees_positive (h : Admissible n μ) {k : ℕ} (hk : 0 < k) :
    TypeC.multiplicity (realDegrees μ) k = TypeC.multiplicity μ k := by
  rw [multiplicity_eq_sub,multiplicity_eq_sub,realDegrees_column h hk,
    realDegrees_column h (k := k+1) (Nat.succ_pos _)]

def realKind (k : ℕ) : FactorKind :=
  if 2 ≤ k then .complex ((k : ℝ)-1) else .real

theorem order_of_lists (h : Admissible n μ) {u : Fin (n - column μ 2) → ℝ}
    (S : AngularLists (realDegrees μ) u realKind Λ t) (k : Set.range (realDegrees μ)) :
    RealOrder μ (S.data.factor k) (decide (k.val = 1)) := by
  have hc : TypeC.multiplicity (realDegrees μ) k.val = (S.data.factor k).n + 1 := by
    simpa only [TypeC.multiplicity,Fintype.card_subtype] using S.order k
  by_cases hd : 2 ≤ k.val
  · refine .complex k.val hd ?_ ((realDegrees_positive h (show 0 < k.val by omega)).symm.trans hc)
    rw [S.factor_kind,realKind,if_pos hd]
  · refine .residual ?_ ?_
    · rw [S.factor_kind,realKind,if_neg hd]
    · rcases (show k.val = 0 ∨ k.val = 1 by omega) with h₀|h₁
      · simpa [h₀,realDegrees_even h] using hc
      · simpa [h₁,realDegrees_odd h] using hc

end Rows
end ClassicalFPP.SectionNine
