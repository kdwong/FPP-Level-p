import AlgebraicFPP.Symplectic.SiegelBlockCartan
import AlgebraicFPP.Symplectic.RowDeviation
import ClassicalFPP.UnitaryBlockInduction

/-! Translation of the central part of the general linear inducing character. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace SiegelBlocks

open SymplecticSum Rows

theorem row_counts {r n : ℕ} (c : Fin r → ℝ) (a : Fin r → Fin n)
    (w : Fin n → ℕ) (hw : ∀ j, (Finset.univ.filter fun i ↦ a i = j).card = w j)
    (l : Fin n → ℝ) (hl : StrictMono l) (hc : ∀ i, c i = l (a i)) (k : Fin n) :
    (∑ j, if j < k then (w j : ℝ) else 0) = (lower c (l k) : ℝ) ∧
    (w k : ℝ) = (equal c (l k) : ℝ) ∧
    (∑ j, if k < j then (w j : ℝ) else 0) =
      (r : ℝ) - lower c (l k) - equal c (l k) := by
  have h₁ : (∑ j, if j < k then (w j : ℝ) else 0) = (lower c (l k) : ℝ) := by
    have e := sum_by_block a w hw (fun j ↦ if j < k then 1 else 0)
    simp only [Finset.sum_boole,Nat.cast_id,mul_ite,mul_one,mul_zero] at e
    simp only [lower,hc,hl.lt_iff_lt]
    exact_mod_cast e.symm
  have h₂ : (w k : ℝ) = (equal c (l k) : ℝ) := by
    simp only [equal,hc,hl.injective.eq_iff,hw]
  refine ⟨h₁,h₂,?_⟩
  have all : (∑ j, (w j : ℝ)) = (r : ℝ) := by
    have e := sum_by_block a w hw (fun _ ↦ 1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    exact_mod_cast e.symm
  have h₃ : (∑ j, (w j : ℝ)) = (∑ j, if j < k then (w j : ℝ) else 0) +
      (w k : ℝ) + ∑ j, if k < j then (w j : ℝ) else 0 := by
    have he : (∑ j, if j = k then (w j : ℝ) else 0) = (w k : ℝ) := by simp
    conv_rhs => lhs; rhs; rw [← he]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [all,h₁,h₂] at h₃
  linarith only [h₃]

variable {p q : ℕ} (α : Weight p) (β : Weight q) (d : UnitaryBlockDatum p q)
  (hd : d.IsValid)

def offset (p q : ℕ) : ℝ := ((p : ℝ) + q + 1) / 2

theorem centre_of_rows
    (hs : StrictMono (label d (offset p q)))
    (hu : ∀ k, (Finset.univ.filter fun i ↦ d.topBlock i = k).card = (d.block k).topSize)
    (hv : ∀ k, (Finset.univ.filter fun i ↦ d.bottomBlock i = k).card = (d.block k).bottomSize)
    (ht : ∀ i, atRow α β i = label d (offset p q) (d.topBlock i))
    (hb : ∀ j, atRow β α j = label d (offset p q) (d.bottomBlock j))
    (k : Fin d.length) :
    Rows.centre α β (label d (offset p q) k) = d.leviContent k - ((p : ℝ) + q + 1) := by
  obtain ⟨tu,te,tl⟩ := row_counts _ d.topBlock (fun i ↦ (d.block i).topSize)
    hu _ hs ht k
  obtain ⟨bu,be,bl⟩ := row_counts _ d.bottomBlock (fun i ↦ (d.block i).bottomSize)
    hv _ hs hb k
  unfold Rows.centre UnitaryBlockDatum.leviContent UnitaryBlockDatum.rhoRadical
  have dis (P : Prop) [Decidable P] (x y : ℝ) :
      (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
    split <;> simp
  simp only [dis,Finset.sum_add_distrib]
  rw [tu,bu,tl,bl]
  unfold label offset at te be ⊢
  linarith only [te,be]

include hd in
/-- The factor centre before twisting differs from its unitary value
by the full determinant weight. -/
theorem centre (ht : ∀ i, atRow α β i = label d (offset p q) (d.topBlock i))
    (hb : ∀ j, atRow β α j = label d (offset p q) (d.bottomBlock j))
    (k : Fin d.length) :
    Rows.centre α β (label d (offset p q) k) = d.leviContent k - ((p : ℝ) + q + 1) :=
  centre_of_rows α β d (label_strictMono d hd _) hd.2.2.1 hd.2.2.2.1 ht hb k

end SiegelBlocks
end ClassicalFPP.SectionFive
