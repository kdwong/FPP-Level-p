import SharedGK.Modules.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

/-! Regular positive refinements of a real exponent on a finite set. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionFour

/-- A positive regular grading refining the weak order of a real
parameter. Break equalities by a fixed enumeration of the blocks. -/
theorem exists_positive_order_refinement {B : Type} [Fintype B] (u : B → ℝ) :
    ∃ d : B → ℝ, (∀ i, 0 < d i) ∧ Function.Injective d ∧
      ∀ i j, u i < u j → d i < d j := by
  classical
  let e := Fintype.equivFin B
  let f (i : B) := toLex (u i, e i)
  let S (i : B) := Finset.univ.filter (fun j ↦ f j < f i)
  let d (i : B) := ((S i).card : ℝ) + 1
  have hs (i j : B) (h : f i < f j) : d i < d j := by
    have hh : S i ⊂ S j := by
      constructor
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
      · intro he
        exact lt_irrefl _ (Finset.mem_filter.mp
          (he (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2
    exact add_lt_add_left (Nat.cast_lt.mpr (Finset.card_lt_card hh)) _
  refine ⟨d, fun i ↦ by unfold d; positivity, ?_, fun i j h ↦ hs i j (Prod.Lex.left _ _ h)⟩
  intro i j hij
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact False.elim ((hs i j h).ne hij)
  · exact e.injective (congrArg Prod.snd (toLex.injective h))
  · exact False.elim ((hs j i h).ne hij.symm)

end ClassicalFPP.SectionFour
