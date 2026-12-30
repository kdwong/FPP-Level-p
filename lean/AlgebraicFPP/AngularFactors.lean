import AlgebraicFPP.AngularRecurrence
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp

/-! The normalized exchange factors on the angular eigenspaces. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

/-- Poles and zeros to be avoided at all angular weights. -/
def exceptional (D : Set ℂ) : Set ℂ :=
  (fun z ↦ 1 + z) '' D ∪ (fun z ↦ -1 - z) '' D ∪
  (fun z ↦ 1 - z) '' D ∪ (fun z ↦ -1 + z) '' D

theorem exceptional_countable {D : Set ℂ} (hD : D.Countable) :
    (exceptional D).Countable :=
  (((hD.image _).union (hD.image _)).union (hD.image _)).union (hD.image _)

/-- The eigenvalue of the compact generator is normalized so that
the two noncompact generators raise and lower it by two. -/
structure Factors (D : Set ℂ) (s : ℂ) where
  value : ℂ → ℂˣ
  even : ∀ z, value (-z) = value z
  up : ∀ z ∈ D, (value (z+2) : ℂ) * (s + 1 + z) = (value z : ℂ) * (s - 1 - z)
  down : ∀ z ∈ D, (value (z-2) : ℂ) * (s + 1 - z) = (value z : ℂ) * (s - 1 + z)

private def nonzeroRatio (a b : ℂ) : ℂˣ :=
  if h : a ≠ 0 ∧ b ≠ 0 then Units.mk0 a h.1 / Units.mk0 b h.2 else 1

private theorem ratio_swap (a b : ℂ) : nonzeroRatio b a = (nonzeroRatio a b)⁻¹ := by
  by_cases h : a ≠ 0 ∧ b ≠ 0
  · simp only [nonzeroRatio, dif_pos h, dif_pos h.symm, inv_div]
  · have h' : ¬(b ≠ 0 ∧ a ≠ 0) := mt And.symm h
    simp only [nonzeroRatio, dif_neg h, dif_neg h', inv_one]

private theorem ratio_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (nonzeroRatio a b : ℂ) * b = a := by
  rw [nonzeroRatio, dif_pos ⟨ha,hb⟩, Units.val_div_eq_div_val]
  exact div_mul_cancel₀ a hb

/-- Regular parameters admit simultaneous nonzero multipliers in
both directions, including for nonintegral angular weights. -/
theorem factors_exist {D : Set ℂ} {s : ℂ} (hs : s ∉ exceptional D) :
    Nonempty (Factors D s) := by
  let r (z : ℂ) := nonzeroRatio (s - 1 - z) (s + 1 + z)
  have hr (z : ℂ) : r (-z-2) = (r z)⁻¹ := by
    unfold r
    rw [show s - 1 - (-z-2) = s + 1 + z by ring,
      show s + 1 + (-z-2) = s - 1 - z by ring, ratio_swap]
  have ho : r (-1) = 1 := by
    unfold r
    rw [show s - 1 - -1 = s by ring, show s + 1 + -1 = s by ring]
    by_cases h : s = 0 <;> simp [nonzeroRatio, h]
  obtain ⟨f, he, hf⟩ := exists_even_solution r hr ho
  have eq (z : ℂ) (h : s ≠ 1 + z) (h' : s ≠ -1 - z) :
      (f (z+2) : ℂ) * (s+1+z) = (f z : ℂ) * (s-1-z) := by
    have ha : s - 1 - z ≠ 0 := fun e ↦ h (by linear_combination e)
    have hb : s + 1 + z ≠ 0 := fun e ↦ h' (by linear_combination e)
    rw [hf, Units.val_mul, mul_comm (r z : ℂ), mul_assoc, show (r z : ℂ) * (s+1+z) =
      s-1-z from ratio_mul ha hb]
  refine ⟨⟨f, he, fun z hz ↦ eq z ?_ ?_, ?_⟩⟩
  · exact fun h ↦ hs (Or.inl (Or.inl (Or.inl ⟨z,hz,h.symm⟩)))
  · exact fun h ↦ hs (Or.inl (Or.inl (Or.inr ⟨z,hz,h.symm⟩)))
  · intro z hz
    have h₁ : s ≠ 1 - z := fun h ↦ hs (Or.inl (Or.inr ⟨z,hz,h.symm⟩))
    have h₂ : s ≠ -1 + z := fun h ↦ hs (Or.inr ⟨z,hz,h.symm⟩)
    have ht := eq (-z) (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add])
    rw [show -z + 2 = -(z-2) by ring, he, he, ← sub_eq_add_neg, sub_neg_eq_add] at ht
    exact ht

private theorem reversed_ratio (a b : ℂˣ) (x y : ℂ) (h : (a : ℂ) * x = (b : ℂ) * y) :
    ((a⁻¹ : ℂˣ) : ℂ) * (-y) = ((b⁻¹ : ℂˣ) : ℂ) * (-x) := by
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp
  linear_combination h

/-- The factors for the reversed passage are the inverse factors. -/
def Factors.symm {D : Set ℂ} {s : ℂ} (F : Factors D s) : Factors D (-s) where
  value z := (F.value z)⁻¹
  even z := congrArg Inv.inv (F.even z)
  up z hz := by
    rw [show -s + 1 + z = -(s - 1 - z) by ring, show -s - 1 - z = -(s + 1 + z) by ring]
    exact reversed_ratio _ _ _ _ (F.up z hz)
  down z hz := by
    rw [show -s + 1 - z = -(s - 1 + z) by ring, show -s - 1 + z = -(s + 1 - z) by ring]
    exact reversed_ratio _ _ _ _ (F.down z hz)

end ClassicalFPP.OrdinaryInduction.Angular
