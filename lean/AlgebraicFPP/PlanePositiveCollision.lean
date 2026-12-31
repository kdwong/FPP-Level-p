import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFaceOrder

/-! The exceptional collisions are precisely equal positive parameters. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r m : ℕ} {l : Fin r → ℕ} {x y : Fin r → ℝ} {h : ℝ} {a b d : Grade r}
local notation "I₀" => moving l x h
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "par" => SignedOrder.line x (I₀)



def PositiveCollision (u : Fin r → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < u i ∧ u i = u j

theorem no_collision (hn : ∀ i, 0 ≤ y i) (h₀ : ¬ PositiveCollision y)
    (a : Grade r) (p q : Spaces r) (he : eigenvalue y p = eigenvalue y q) :
    eigenvalue (face y a) p = eigenvalue (face y a) q := by
  rw [face_eq]
  by_cases hz : eigenvalue y p = 0
  · exact Or.inr ⟨hz,he.symm.trans hz⟩
  left
  have hi (i j : Fin r) (hp : y i ≠ 0) (hij : y i = y j) : i = j :=
    Classical.byContradiction fun h ↦ h₀ ⟨i,j,h,(hn i).lt_of_ne (Ne.symm hp),hij⟩
  rcases p with _|(i|i) <;> rcases q with _|(j|j) <;>
    simp only [eigenvalue,weight_pos,weight_neg,neg_eq_zero,neg_inj] at he hz ⊢
  all_goals first | contradiction | exact (hz he).elim | skip
  all_goals first | rw [hi i j hz he] | exfalso; apply hz; linarith [hn i, hn j]

theorem retained_order (pl : Planes m l x h) (t : Ray)
    (h₀ : ¬ PositiveCollision (par t)) (a : Grade r) (p q : Spaces r)
    (he : eigenvalue (par t) p = eigenvalue (par t) q) :
    eigenvalue (face x a) p = eigenvalue (face x a) q :=
  (face_fixed pl t a a p q).mpr (no_collision (line_nonneg pl t) h₀ a p q he)

theorem crossing_degree (pl : Planes m l x h) (t : Ray) {i j : Fin r}
    (hi : i ∈ I₀) (hj : j ∉ I₀) (he : par t i = par t j) :
    l i + 2 < l j := by
  have hy := (pl.strict hi hj t.property).1
  simp only [line,move,if_pos hi,if_neg hj] at he
  exact_mod_cast (show (l i : ℝ) + 2 < l j by linarith)

#print axioms retained_order
#print axioms crossing_degree
end ClassicalFPP.SectionSeven.SignedOrder
