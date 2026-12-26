import ClassicalFPP.SectionSixChainBoundary
import ClassicalFPP.SectionSixVectorRule
import ClassicalFPP.SectionFourRectangleWitnessChoice

/-! The two original highest weights reached by an allowed unitary direction. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix.ChainPosition

variable {p q a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}
  (C : ChainPosition α β ε δ d s)

def topShift (u : UnitaryDirection) (i : Fin p) : Fin a → ℤ :=
  minusculeShift α (if u = .plus then .inl (C.top i) else .inr (C.top i))

def bottomShift (u : UnitaryDirection) (j : Fin q) : Fin b → ℤ :=
  minusculeShift β (if u = .plus then .inr (C.bottom j) else .inl (C.bottom j))

def permitted (u : UnitaryDirection) (i : Fin p) (j : Fin q) : Prop :=
  ¬ C.blocked (if u = .plus then false else true)
    (if u = .plus then d.bottomBlock j else d.topBlock i)

/-- The two compact inequalities and the vector-rule alternatives for
Proposition 6.2. Either choice of orientation may be used. -/
theorem vector_neighbors (hα : Antitone α) (hβ : Antitone β)
    (u : UnitaryDirection) (i : Fin p) (j : Fin q)
    (dom : (d.lowestWeight.shift u i j).IsDominantIntegral)
    (ok : C.permitted u i j) :
    VectorNeighbor ε α (C.topShift u i) ∧ VectorNeighbor δ β (C.bottomShift u j) := by
  have hs := SectionFour.unitaryWeight_directionalStrict_of_shift_dominant _ _ _ _ dom
  cases u
  · have lower : ¬ LowerObstruction β α δ ε (C.bottom j) := fun h ↦ ok ⟨j, rfl, h⟩
    exact ⟨(raise_free_in_chain hα hβ C.top d.lowestWeight.top C.shift C.top_site
      C.top_positive C.top_maximal i hs.1).vector hα,
      (lower_free_in_chain hβ hα C.bottom d.lowestWeight.bottom C.shift C.bottom_site
        C.bottom_positive C.bottom_maximal j hs.2 lower).vector hβ⟩
  have lower : ¬ LowerObstruction α β ε δ (C.top i) := fun h ↦ ok ⟨i, rfl, h⟩
  exact ⟨(lower_free_in_chain hα hβ C.top d.lowestWeight.top C.shift C.top_site
    C.top_positive C.top_maximal i hs.1 lower).vector hα,
    (raise_free_in_chain hβ hα C.bottom d.lowestWeight.bottom C.shift C.bottom_site
      C.bottom_positive C.bottom_maximal j hs.2).vector hβ⟩

/-- If a terminal odd zero is present in a positive block, it has site
one. For a balanced block the opposite site is two and the inward
direction raises the odd row. -/
theorem terminal_top (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hd : d.IsValid) (i : Fin p) (last : (C.top i).val + 1 = a) (hz : α (C.top i) = 0)
    (eq : (d.block (d.topBlock i)).topSize = (d.block (d.topBlock i)).bottomSize) :
    ε = 1 ∧ δ = 0 ∧ (d.block (d.topBlock i)).content - s = 1 / 2 ∧
      (d.block (d.topBlock i)).shape = .parallelogramMinus ∧
        ∃ j, d.bottomBlock j = d.topBlock i ∧ site β δ (C.bottom j) = 2 := by
  have obs : LowerObstruction α β ε δ (C.top i) := ⟨C.top_positive i, .inl ⟨last, hz⟩⟩
  have hs : site α ε (C.top i) = ε := by unfold site; omega
  rcases obs.site_cases hε with ⟨one, ho, he, _, half⟩ | ⟨j, low, _⟩
  swap
  · omega
  let k := d.topBlock i
  have bad : C.blocked true k := ⟨i, rfl, obs⟩
  have nt : (d.block k).shape ≠ .trapezoid := by
    intro e
    have hh := (hd.1 k).2.1
    change (d.block k).topSize = (d.block k).bottomSize at eq
    rw [e] at hh
    simp [eq] at hh
  have fit := C.blocked_inward hε hδ hα hβ hd true k bad nt
  have shape : (d.block k).shape = .parallelogramMinus :=
    fit.resolve_left (fun r ↦ (C.blocked_rectangle hε hδ hα hβ hd true k bad r).2 (by omega))
  obtain ⟨j, hj, loc⟩ := C.mate_top hd k eq i rfl
  refine ⟨ho, he, (C.top_content i).symm.trans half, shape, j, hj, ?_⟩
  norm_num [shape, UnitaryBlock.orientationOffset, one] at loc
  exact_mod_cast (show (site β δ (C.bottom j) : ℝ) = 2 by linarith)

end ClassicalFPP.SectionSix.ChainPosition
