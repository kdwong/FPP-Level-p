import SharedGK.Modules.Basic
import AlgebraicFPP.SpinSlopeOrder
import AlgebraicFPP.PositiveOrderRefinement

/-! The order of the crossed roots in the exceptional spin deformation.
There are fixed chambers a,b and, at each parameter, a dominant chamber d.
The path d to a to b to -d crosses only nonnegative roots. Thus the
argument never evaluates a backward operator on the entire module. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionFour
variable {r : ℕ}
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- Refine a weak signed order by a specified regular signed order. -/
theorem refine_by (x : Fin r → ℝ) (a : Grade r) :
    ∃ b : Grade r, ∀ p q : Idx, w b.val p < w b.val q ↔
      w x p < w x q ∨ w x p = w x q ∧ w a.val p < w a.val q := by
  obtain ⟨z,hz,ho⟩ := exists_signedFlag_opposite_refinement
    (opposite a).val x (opposite a).property
  exact ⟨⟨z,hz⟩,fun p q ↦ (ho p q).trans
    (or_congr Iff.rfl (and_congr Iff.rfl (opposite_lt a q p)))⟩

/-- Both orders refine the slope. Inside each common slope the
first order refines the initial exponent and the second reverses it. -/
structure BlockOrders (x : Fin r → ℝ) (I : Finset (Fin r)) (a b : Grade r) : Prop where
  primary : ∀ p q, w a.val p < w a.val q → w (slope I) p ≤ w (slope I) q
  secondary : ∀ p q, w a.val p < w a.val q → w (slope I) p = w (slope I) q →
    w x p ≤ w x q
  reverse : ∀ p q, w b.val p < w b.val q ↔
    w (slope I) p < w (slope I) q ∨
    w (slope I) p = w (slope I) q ∧ w a.val q < w a.val p

theorem block_orders (x : Fin r → ℝ) (I : Finset (Fin r)) :
    ∃ a b : Grade r, BlockOrders x I a b := by
  obtain ⟨y,hy,hi,_⟩ := exists_positive_order_refinement x
  obtain ⟨c,hc⟩ := refine_by x (initial hy hi)
  obtain ⟨a,ha⟩ := refine_by (slope I) c
  obtain ⟨z,hz,ho⟩ := exists_signedFlag_opposite_refinement a.val (slope I) a.property
  refine ⟨a,⟨z,hz⟩,?_,?_,ho⟩
  · intro p q h
    exact ((ha p q).mp h).elim le_of_lt (fun e ↦ e.1.le)
  intro p q h he
  have h' := ((ha p q).mp h).resolve_left (not_lt_of_ge he.ge)
  exact ((hc p q).mp h'.2).elim le_of_lt (fun e ↦ e.1.le)

variable {x : Fin r → ℝ} {I : Finset (Fin r)} {a b d : Grade r}

def Dominant (y : Fin r → ℝ) (d : Grade r) : Prop :=
  ∀ p q, w d.val p < w d.val q → w y p ≤ w y q

theorem Dominant.forward {y : Fin r → ℝ} (H : Dominant y d) (c : Grade r) :
    Forward y d c := fun p q hc ↦ H p q hc.1

theorem Dominant.opposite_forward {y : Fin r → ℝ} (H : Dominant y d) (c : Grade r) :
    Forward y c (opposite d) :=
  fun p q hc ↦ H p q ((opposite_lt d q p).mp hc.2)

namespace BlockOrders
variable (B : BlockOrders x I a b)
include B

theorem internal : Respects (fun p q ↦ w (slope I) p = w (slope I) q) a b := by
  intro p q h
  exact (((B.reverse q p).mp h.2).resolve_left (not_lt_of_ge (B.primary p q h.1))).1.symm

theorem fixed (v : ℝ) : Forward (move I x v) a b := by
  intro p q h
  have e := B.internal p q h
  rw [weight_move, weight_move, e]
  exact add_le_add_left (B.secondary p q h.1 e) _

/-- A sorting crossing goes from smaller slope on the larger
exponent to larger slope on the smaller exponent. At a tie the
order agrees with a. The last crossing stage has increasing slope. -/
theorem at_parameter (v : ℝ) :
    ∃ d : Grade r, Dominant (move I x v) d ∧
      Respects (fun p q ↦ w (slope I) q < w (slope I) p ∧
        w (move I x v) p < w (move I x v) q) d a ∧
      Active I b (opposite d) := by
  obtain ⟨d,hd⟩ := refine_by (move I x v) a
  have hdom : Dominant (move I x v) d :=
    fun p q h ↦ ((hd p q).mp h).elim le_of_lt (fun e ↦ e.1.le)
  have sort : Respects (fun p q ↦ w (slope I) q < w (slope I) p ∧
      w (move I x v) p < w (move I x v) q) d a := by
    intro p q h
    have hlt := ((hd p q).mp h.1).resolve_right (fun e ↦ e.2.asymm h.2)
    refine ⟨(B.primary q p h.2).lt_of_ne (fun e ↦ hlt.not_ge ?_),hlt⟩
    rw [weight_move, weight_move, e]
    exact add_le_add_left (B.secondary q p h.2 e) _
  refine ⟨d,hdom,sort,?_⟩
  intro p q h
  rcases (B.reverse p q).mp h.1 with lt | ⟨e,ha⟩
  · exact lt
  exact ((sort p q ⟨(opposite_lt d q p).mp h.2,ha⟩).1.ne e.symm).elim

end BlockOrders
end ClassicalFPP.SectionSeven.SignedOrder
