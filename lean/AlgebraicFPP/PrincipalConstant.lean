import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralizer
import AlgebraicFPP.PlaneGradingBlocks
import ClassicalFPP.SectionSevenOpposition

/-! The equalities of all signed weights at an interior parameter imply their equalities on the closed ray. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix
variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {a : Grade c}

def interiorParameter (x : Fin c → ℝ) (I : Finset (Fin c)) : Fin c → ℝ :=
  move I x 1

theorem Refines.interior (h : Refines a x I) : Dominant (interiorParameter x I) a := by
  intro p q hp
  rw [interiorParameter,weight_move,weight_move,one_mul,one_mul]
  exact add_le_add (h.parameter _ _ hp) (h.direction _ _ hp)

theorem eigenvalue_move (p : Spaces c) (v : ℝ) :
    eigenvalue (move I x v) p = eigenvalue x p + v * eigenvalue (slope I) p := by
  cases p with
  | none => simp [eigenvalue]
  | some p => exact weight_move I x v p

theorem Refines.equal (h : Refines a x I)
    (p q : Spaces c) (he : eigenvalue (interiorParameter x I) p = eigenvalue (interiorParameter x I) q) :
    eigenvalue x p = eigenvalue x q ∧ eigenvalue (slope I) p = eigenvalue (slope I) q := by
  rw [interiorParameter,eigenvalue_move,eigenvalue_move,one_mul,one_mul] at he
  have ha : Dominant x a := h.parameter
  have hb : Dominant (slope I) a := h.direction
  rcases lt_trichotomy (eigenvalue a.val p) (eigenvalue a.val q) with hm|hm|hm
  · have h₁ := ha.relative p q hm
    have h₂ := hb.relative p q hm
    constructor <;> linarith
  · have := SignedOrder.grade_injective a hm
    subst q
    exact ⟨rfl,rfl⟩
  · have h₁ := ha.relative q p hm
    have h₂ := hb.relative q p hm
    constructor <;> linarith

theorem Refines.fixed (h : Refines a x I) (t : Ray)
    (p q : Spaces c) (he : eigenvalue (interiorParameter x I) p = eigenvalue (interiorParameter x I) q) :
    eigenvalue (SignedOrder.line x I t) p = eigenvalue (SignedOrder.line x I t) q := by
  obtain ⟨h₁,h₂⟩ := h.equal p q he
  rw [SignedOrder.line,eigenvalue_move,eigenvalue_move,h₁,h₂]

#print axioms Refines.fixed
end ClassicalFPP.SectionSeven.SignedOrder
