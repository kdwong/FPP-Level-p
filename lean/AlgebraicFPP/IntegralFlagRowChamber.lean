import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.SectionSixStandardCompactPositive
import ClassicalFPP.SectionSixOrientedBasis

/-! Changing the sign of the final plane in an even row leaves the
positive compact roots unchanged. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
namespace ClassicalFPP.SectionSix

theorem RowSigns.chamber {n δ : ℕ} (s : RowSigns n δ)
    {V : Type} [AddCommGroup V] (e : Fin n → V) (p q : V →+ ℝ)
    (hp : ∀ i, 0 < p (e i)) (ho : StrictAnti (fun i ↦ p (e i)))
    (hq : ∀ i, q (e i) = if s.flip i then -p (e i) else p (e i))
    {ν : V} (hν : ν ∈ compactRowCoordinateRoots (Fin δ) e) :
    q ν ≠ 0 ∧ (0 < p ν ↔ 0 < q ν) := by
  have h₁ (i j : Fin n) (h : i < j) :
      0 < q (e i) - q (e j) ∧ 0 < q (e i) + q (e j) := by
    have hi : s.flip i ≠ true := by
      intro hh
      have := (s.terminal i hh).2
      omega
    have ht : p (e j) < p (e i) := ho h
    rw [hq, if_neg hi, hq]
    split <;> constructor <;> linarith [hp j]
  have h₂ (i j : Fin n) (h : i ≠ j) : 0 < q (e i) + q (e j) := by
    rcases lt_or_gt_of_ne h with hl | hl
    · exact (h₁ i j hl).2
    rw [add_comm]
    exact (h₁ j i hl).2
  rcases hν with ⟨_, (⟨⟨k⟩, i, h | h⟩ | ⟨i, j, hij, h | h | h⟩)⟩ <;> subst ν
  · have hi : s.flip i ≠ true := fun h ↦ by have := (s.terminal i h).1; have := k.isLt; omega
    rw [hq,if_neg hi]
    exact ⟨(hp i).ne',Iff.rfl⟩
  · have hi : s.flip i ≠ true := fun h ↦ by have := (s.terminal i h).1; have := k.isLt; omega
    rw [map_neg,map_neg,hq,if_neg hi]
    exact ⟨neg_ne_zero.mpr (hp i).ne',Iff.rfl⟩
  · rw [map_sub,map_sub]
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact ⟨(h₁ i j hl).1.ne',iff_of_true (sub_pos.mpr (ho hl)) (h₁ i j hl).1⟩
    have ht : q (e i) < q (e j) := sub_pos.mp (h₁ j i hl).1
    exact ⟨sub_ne_zero.mpr ht.ne,iff_of_false (not_lt.mpr (sub_nonpos.mpr (ho hl).le))
      (not_lt.mpr (sub_nonpos.mpr ht.le))⟩
  · rw [map_add,map_add]
    exact ⟨(h₂ i j hij).ne', iff_of_true (add_pos (hp i) (hp j)) (h₂ i j hij)⟩
  rw [map_neg,map_neg,map_add,map_add]
  exact ⟨neg_ne_zero.mpr (h₂ i j hij).ne', iff_of_false
    (not_lt.mpr (neg_nonpos.mpr (add_pos (hp i) (hp j)).le))
    (not_lt.mpr (neg_nonpos.mpr (h₂ i j hij).le))⟩

#print axioms RowSigns.chamber
end ClassicalFPP.SectionSix
