import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFixedRoots

/-! Vanishing of opposite pairs of weights in odd split rank, including repeated zeros. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix
variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {a : Grade c}


theorem odd_axis_zero (h : LineMotion 0 x I) (hc : c % 2 = 1)
    (t : Ray) (i : Fin c) (hi : x i = 0) : SignedOrder.line x I t i = 0 := by
  obtain ⟨j,hj,hz⟩ := h.fixedZero rfl hc
  have hn : i ∉ I := by
    intro hm
    have := h.mixed i hm j hj
    linarith
  simp [SignedOrder.line,move,hi,hn]

theorem odd_reversal (h : LineMotion 0 x I) (hc : c % 2 = 1)
    (t : Ray) (p q : Spaces c) :
    eigenvalue x p + eigenvalue x q = 0 →
    eigenvalue (SignedOrder.line x I t) p + eigenvalue (SignedOrder.line x I t) q = 0 := by
  have hs (i j : Fin c) (e : x i + x j = 0) :
      SignedOrder.line x I t i + SignedOrder.line x I t j = 0 := by
    rw [odd_axis_zero h hc t i (by linarith [h.nonneg i,h.nonneg j]),
      odd_axis_zero h hc t j (by linarith [h.nonneg i,h.nonneg j]),add_zero]
  have he (i j : Fin c) (e : x i = x j) :
      SignedOrder.line x I t i = SignedOrder.line x I t j :=
    le_antisymm (((h.same_face t.property).1 i j).mpr e.le)
      (((h.same_face t.property).1 j i).mpr e.ge)
  rcases p with _|(i|i) <;> rcases q with _|(j|j) <;>
    simp only [eigenvalue,weight_pos,weight_neg,zero_add,add_zero,neg_eq_zero,add_neg_eq_zero,
      neg_add_eq_zero,← neg_add] <;>
    first | exact fun e ↦ e | exact hs _ _ | exact he _ _ | exact odd_axis_zero h hc t _

#print axioms odd_reversal
end ClassicalFPP.SectionSeven.SignedOrder
