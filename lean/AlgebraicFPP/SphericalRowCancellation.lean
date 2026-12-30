import AlgebraicFPP.SphericalCartanRow

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

/-- Equality of finite multisets can be used one fibre at a time.
Inclusion of one fibre in the other then implies equality. -/
private theorem reverse_fibre {α β : Type} [Finite α] {f g : α → β}
    (e : Equiv.Perm α) (he : ∀ i, f (e i) = g i)
    (b : β) (h : ∀ i, g i = b → f i = b) :
    ∀ i, f i = b → g i = b := by
  let S := {i : α // f i = b}
  let u : S → S := fun i ↦ ⟨e.symm i.val, h _ (by
    rw [← he, e.apply_symm_apply]
    exact i.property)⟩
  have hu : Function.Injective u := by
    intro i j hij
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val hij))
  intro i hi
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hu ⟨i,hi⟩
  have hi' : e.symm j.val = i := congrArg Subtype.val hj
  rw [← he,← hi',e.apply_symm_apply]
  exact j.property

private theorem row_value_strict [NeZero t] {ν μ : I → ℝ} {i j : I} (a : T) (h : μ i < ν j) :
    sphericalRow t μ (lowerOrder n t (i,a)) ≠
      sphericalRow t ν (lowerOrder n t (j,0)) := by
  rw [sphericalRow_block,sphericalRow_block]
  have ht : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have hl : μ i / t + ((t : ℝ) - 1) / 2 - a.val <
      ν j / t + ((t : ℝ) - 1) / 2 - (0 : Fin t).val := by
    have hq := div_lt_div_of_pos_right h ht
    simp only [Fin.val_zero,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) a.val]
  have hne := Complex.ofReal_injective.ne (ne_of_lt hl)
  push_cast at hne
  exact hne

/-- For decreasing parameters, the greatest entry of the first block
where the parameters differ cannot be supplied by a later block of the
smaller parameter. This argument permits repetitions and overlapping blocks. -/
private theorem upper_row_le [NeZero t] {ν μ : I → ℝ} (hμ : Antitone μ)
    (e : Equiv.Perm (Fin ((n+1)*t))) (he : ∀ k, sphericalRow t ν (e k) = sphericalRow t μ k)
    (j : I) (hj : ∀ i < j, ν i = μ i) : ν j ≤ μ j := by
  by_contra! h
  let z := sphericalRow t ν (lowerOrder n t (j,0))
  have hsub : ∀ k, sphericalRow t μ k = z → sphericalRow t ν k = z := by
    intro k
    obtain ⟨⟨i,a⟩,rfl⟩ := (lowerOrder n t).surjective k
    intro hk
    by_cases hi : i < j
    · rw [sphericalRow_block,hj i hi,← sphericalRow_block]
      exact hk
    · exact (row_value_strict a ((hμ (le_of_not_gt hi)).trans_lt h) hk).elim
  exact row_value_strict (0 : T) h (reverse_fibre e he z hsub _ rfl)

/-- A union of equally long strings with real decreasing centres
determines the ordered centres, in every positive block size. -/
theorem sphericalRow_cancel [NeZero t] {ν μ : I → ℝ} (hν : Antitone ν) (hμ : Antitone μ)
    (e : Equiv.Perm (Fin ((n+1)*t))) (he : ∀ k, sphericalRow t ν (e k) = sphericalRow t μ k) :
    ν = μ := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    exact le_antisymm (upper_row_le hμ e he j ih)
      (upper_row_le hν e.symm (by intro k; rw [← he,e.apply_symm_apply])
        j (fun i h ↦ (ih i h).symm))

end ClassicalFPP.SectionNine.CompactInduction
