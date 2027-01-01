import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineParity

/-! The three rows of Proposition 9.2. The index $q$ of Vogan,
Definition 7.6, is one. Rows are numbered from zero and column
heights are indexed from one. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionNine
namespace Rows

variable {n N : ℕ} {μ ν : Fin n → ℕ} {i j : Fin n} {F : Factor}

private theorem first_short (hm : Antitone μ) {k : ℕ} (hi : μ i < k)
    (h : ∀ b, b < i → k ≤ μ b) : column μ k = i.val := by
  apply column_eq_of_below hm k i.val i.isLt.le
  intro a
  exact ⟨fun ha ↦ show a < i from lt_of_not_ge fun hia ↦ hi.not_ge (ha.trans (hm hia)),
    fun ha ↦ h a ha⟩

/-- The highest weight of the adjoint type in a block of equal
positive entries $k$, after restoration of the lowest weight. -/
def adjointRow (μ : Fin n → ℕ) (k : ℕ) (a : Fin n) : ℕ :=
  if a.val = column μ (k+1) then k+1
  else if a.val+1 = column μ k then k-1 else μ a

theorem Block.adjointRow_eq (h : Block μ i j) :
    move μ i j = adjointRow μ (μ j) := by
  have hi : column μ (μ j+1) = i.val := first_short h.order
    (h.same.trans_lt (Nat.lt_succ_self _)) (fun a ha ↦ h.same ▸ h.before a ha)
  have hj : column μ (μ j) = j.val+1 := by
    apply column_eq_of_below h.order _ _ j.isLt
    intro a
    exact ⟨fun ha ↦ by
      have : a ≤ j := le_of_not_gt (fun hja ↦ (h.after a hja).not_ge ha)
      omega, fun ha ↦ h.order (by omega)⟩
  funext a
  rw [move, adjointRow, hi, hj]
  by_cases ha : a = i
  · subst a
    simp only [if_true, h.same]
  by_cases hj' : a = j
  · subst a
    simp [ha, Fin.val_inj]
  simp [ha, hj', Fin.val_inj]

/-- Write $μ=(γ,1^{q_1})$, where each entry of $γ$ is at least two.
The real even factor gives $(γ,2,1^{q_1})$, including when $q_1=0$.
See Vogan, Lemmas 8.8 and 9.1. -/
def symmetricRow (μ : Fin n → ℕ) (a : Fin n) : ℕ :=
  if a.val < column μ 2 then μ a
  else if a.val = column μ 2 then 2
  else if a.val ≤ column μ 1 then 1 else 0

theorem RealBlock.symmetricRow_eq (h : RealBlock N μ i j) :
    insertTwo μ i j = symmetricRow μ := by
  have hi := first_short h.order h.short h.before
  have hj := first_short h.order (show μ j < 1 by rw [h.empty]; decide) h.nonzero
  funext a
  have h₁ := below_column h.order 1 a
  have h₂ := below_column h.order 2 a
  rw [hi] at h₂
  rw [hj] at h₁
  have := h.ordered
  rw [symmetricRow, hi, hj, insertTwo]
  split_ifs <;> omega

/-- For the odd real factor, twisting the input and the output by
the determinant exchanges the two parity lists. -/
theorem RealChange.vogan_row {b : Bool} (h : RealChange μ F b ν) :
    (∃ k : ℕ, 2 ≤ k ∧ F.kind = .complex ((k : ℝ)-1) ∧ ν = adjointRow μ k) ∨
    (F.kind = .real ∧ ν = if b then complement (symmetricRow (complement μ))
                                    else symmetricRow μ) := by
  cases h with
  | complex h hk he => exact .inl ⟨_, hk, he, h.adjointRow_eq⟩
  | even he h hf =>
    subst b
    exact .inr ⟨hf, h.symmetricRow_eq⟩
  | oddParity he h hf =>
    subst b
    exact .inr ⟨hf, congrArg complement h.symmetricRow_eq⟩

end Rows
namespace TypeC
open Rows

variable {n : ℕ} {μ ν : Fin n → ℕ} {i j : Fin n} {F : Factor}

/-- The traceless exterior square of the quaternionic residual factor
contributes one at each of the first two zero positions. -/
def alternatingRow (μ : Fin n → ℕ) (a : Fin n) : ℕ :=
  if a.val < column μ 1 then μ a else if a.val < column μ 1 + 2 then 1 else 0

theorem Residual.alternatingRow_eq (h : Residual μ i j) :
    insertTwo μ i j = alternatingRow μ := by
  have hi := Rows.first_short h.order (show μ i < 1 by rw [h.empty]; decide) h.before
  funext a
  have h₁ := below_column h.order 1 a
  rw [hi] at h₁
  have := h.adjacent
  rw [alternatingRow, hi, insertTwo]
  split_ifs <;> omega

theorem Change.vogan_row (h : Change μ F ν) :
    (∃ k : ℕ, 0 < k ∧ F.kind = .complex ((k : ℝ)+1) ∧ ν = adjointRow μ k) ∨
    (F.kind = .quaternionic ∧ ν = alternatingRow μ) := by
  cases h with
  | complex h he => exact .inl ⟨_, h.positive, he, h.adjointRow_eq⟩
  | residual h he => exact .inr ⟨he, h.alternatingRow_eq⟩

end TypeC

#print axioms Rows.RealChange.vogan_row
#print axioms TypeC.Change.vogan_row

end ClassicalFPP.SectionNine
