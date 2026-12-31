import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralizer
import AlgebraicFPP.PlaneCircleSigns

/-! The oriented linear equation separating two adjacent signed chambers. -/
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

theorem flip (x : Fin r → ℝ) (p : Ix) : w x p.swap = -w x p := by
  cases p <;> simp

theorem axis_swap (p : Ix) : ax p.swap = ax p := by cases p <;> rfl

theorem swap_ne (p : Ix) : p.swap ≠ p := by cases p <;> simp

theorem same_axis (h : ax u = ax p) : u = p ∨ u = p.swap := by
  rcases p with i|i <;> rcases u with k|k <;> change k = i at h <;> simp [h]

theorem mirror (h : Crosses a b p q) : Crosses a b q.swap p.swap := by
  exact ⟨by rw [flip,flip]; exact neg_lt_neg h.1,by rw [flip,flip]; exact neg_lt_neg h.2⟩

theorem single (ad : Adjacent a b) (h : Crosses a b p q)
    (he : ∀ x : Fin r → ℝ, w x u = -w x p) (e : Crosses a b u q) : False := by
  have hq : Crosses a b q.swap q := by
    refine ⟨?_,?_⟩
    · rw [flip]; linarith [h.1,e.1,he a.val]
    rw [flip]; linarith [h.2,e.2,he b.val]
  have hp := (ad _ _ _ _ h hq (ax p)).mp (Or.inl rfl)
  rw [axis_swap] at hp
  rcases same_axis (or_self_iff.mp hp) with heq|heq
  · exact h.1.ne (congrArg (w a.val) heq)
  exact e.1.ne ((he a.val).trans (by rw [heq,flip,neg_neg]))

theorem ordered (ad : Adjacent a b) (h : Crosses a b p q) (e : Crosses a b u v)
    (hp : ax u = ax p) (hq : ax v = ax q) : ∀ x : Fin r → ℝ, w x v - w x u = w x q - w x p := by
  rcases same_axis hp with rfl|rfl <;> rcases same_axis hq with rfl|rfl
  · exact fun _ ↦ rfl
  · exfalso
    apply single ad (mirror h) _ (mirror e)
    intro x
    rw [flip,flip]
  · exact (single ad h (fun x ↦ flip x _) e).elim
  exfalso
  have he := e.1
  rw [flip,flip,neg_lt_neg_iff] at he
  exact h.1.not_ge he.le

theorem parallel (ad : Adjacent a b) (h : Crosses a b p q) (e : Crosses a b u v)
    (x : Fin r → ℝ) : w x v - w x u = w x q - w x p := by
  have eq := ad _ _ _ _ e h
  have hu := (eq (ax u)).mp (Or.inl rfl)
  have hv := (eq (ax v)).mp (Or.inr rfl)
  have hp := (eq (ax p)).mpr (Or.inl rfl)
  have hq := (eq (ax q)).mpr (Or.inr rfl)
  have : ax u = ax p ∧ ax v = ax q ∨ ax v = ax p ∧ ax u = ax q := by grind
  rcases this with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ordered ad h e h₁ h₂ x
  have hh := ordered ad h (mirror e) ((axis_swap v).trans h₁) ((axis_swap u).trans h₂) x
  rw [flip,flip] at hh
  linarith

#print axioms parallel
end Wall
end ClassicalFPP.SectionSeven.SignedOrder
