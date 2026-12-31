import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallPoint
import AlgebraicFPP.PlaneOtherExchange

/-! The two possible degeneracies of the centralizer at an adjacent wall. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r : ℕ} {a b : Grade r} {p q u v : Fin r ⊕ Fin r}
    {x y d : Fin r → ℝ}
local notation "Ix" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Ix → Fin r)

namespace Wall

open OrdinaryGrading.PairedLines PlaneRotation
variable {i k : Fin r}

theorem isolated_regular (a : Grade r) (i : Fin r) : Isolated a.val i := by
  constructor
  · intro e
    exact Sum.inl_ne_inr (a.property (show w a.val (.inl i) = w a.val (.inr i) by simp [e]))
  intro j he
  rcases abs_eq_abs.mp he with e|e
  · exact Sum.inl.inj (a.property (show w a.val (.inl j) = w a.val (.inl i) from e))
  exact (Sum.inl_ne_inr (a.property (show w a.val (.inl j) = w a.val (.inr i) from e))).elim

theorem abs_entry (x : Fin r → ℝ) (p : Ix) : |w x p| = |x (ax p)| := by
  cases p <;> simp

namespace Point
variable (H : Point a b p q y)
include H

theorem support (h : u ≠ v) (e : w y u = w y v) (n : Fin r) :
    (n = ax p ∨ n = ax q) ↔ (n = ax u ∨ n = ax v) := by
  rcases lt_or_gt_of_ne (a.property.ne h) with ha|ha
  · exact H.adjacent _ _ _ _ H.crosses (H.equal _ _ ha e) n
  exact (H.adjacent _ _ _ _ H.crosses (H.equal _ _ ha e.symm) n).trans or_comm

theorem zero (h : y i = 0) : ax p = i ∧ ax q = i := by
  have he := H.support (u := .inl i) (v := .inr i) Sum.inl_ne_inr (by simp [h])
  exact ⟨or_self_iff.mp ((he (ax p)).mp (Or.inl rfl)),or_self_iff.mp ((he (ax q)).mp (Or.inr rfl))⟩

theorem same (h : i ≠ k) (e : |y i| = |y k|) (n : Fin r) :
    (n = ax p ∨ n = ax q) ↔ (n = i ∨ n = k) := by
  rcases abs_eq_abs.mp e with hh|hh
  · exact H.support (u := .inl i) (v := .inl k) (fun e ↦ h (Sum.inl.inj e)) hh n
  exact H.support (u := .inl i) (v := .inr k) Sum.inl_ne_inr hh n

theorem isolated (hi : i ≠ ax p) (hk : i ≠ ax q) : Isolated y i := by
  refine ⟨fun e ↦ hi (H.zero e).1.symm,?_⟩
  intro j he
  by_contra h
  exact ((H.same h he i).mpr (Or.inr rfl)).elim hi hk

theorem other_planes (h : ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) :
    ∀ n ∈ others i k, Isolated y n := by
  intro n hn
  rw [mem_others] at hn
  apply H.isolated <;> grind

theorem pair_level (hd : ax p ≠ ax q) :
    w y p ≠ 0 ∧ ∀ n, |y n| = |w y p| ↔ n = ax p ∨ n = ax q := by
  have he : |y (ax p)| = |y (ax q)| := by rw [←abs_entry,←abs_entry,H.tied]
  constructor
  · intro e
    have hh : y (ax p) = 0 := abs_eq_zero.mp (by rw [←abs_entry,e,abs_zero])
    exact hd (H.zero hh).2.symm
  intro n
  rw [abs_entry]
  refine ⟨fun h ↦ ?_,?_⟩
  · by_cases hn : n = ax p
    · exact Or.inl hn
    exact (H.same hn h n).mpr (Or.inl rfl)
  rintro (rfl|rfl)
  · rfl
  exact he.symm

omit H in
theorem end_level (h : Point a b (.inr i) (.inl i) y) :
    (∀ n, y n = 0 ↔ n = i) ∧ ∀ n ∈ others i i, Isolated y n := by
  refine ⟨fun n ↦ ⟨fun e ↦ (h.zero e).1.symm,?_⟩,h.other_planes (Or.inl ⟨rfl,rfl⟩)⟩
  rintro rfl
  have e := h.tied
  rw [weight_neg,weight_pos] at e
  linarith

#print axioms pair_level
#print axioms end_level
end Point
end Wall
end ClassicalFPP.SectionSeven.SignedOrder
