import AlgebraicFPP.SpinPlaneCoordinates
import ClassicalFPP.SectionSevenCenters

/-! The infinitesimal character of the exceptional residual group.
Both endpoints of each plane are recorded with their common content.
The unmatched coordinates are 1,...,m. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b} {v : FullIndex a b 0 1 → ℝ} {h : ℝ}

namespace Parameters
variable {C : Cut α β} {x : Fin (rank α β) → ℝ} (P : Parameters C v x)
include P

theorem lower (j : Fin (rank α β)) :
    ∃ i, contents α β 0 1 i = centre (C.degree j) ∧ v i = centre (C.degree j) - x j := by
  obtain ⟨e, he⟩ := P.coordinates
  exact ⟨e (.inl (.inr j)), Prod.mk.inj (he (.inl (.inr j)))⟩

theorem upper (j : Fin (rank α β)) :
    ∃ i, contents α β 0 1 i = centre (C.degree j) ∧ v i = centre (C.degree j) + x j := by
  obtain ⟨e, he⟩ := P.coordinates
  exact ⟨e (.inl (.inl j)), Prod.mk.inj (he (.inl (.inl j)))⟩

theorem planes (E : Exceptional (contents α β 0 1) v h) :
    Planes (multiplicity α β) C.degree x h := by
  refine ⟨C.ordered, C.degrees, P.nonneg, E.short, fun j ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := P.lower j
  rw [← hi]
  exact E.lower i

theorem move_of_negative (E : Exceptional (contents α β 0 1) v h)
    {i : FullIndex a b 0 1} (hi : Retained α β i) (hn : v i < 0) :
    (moving C.degree x h).Nonempty := by
  obtain ⟨e, he⟩ := P.coordinates
  obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
  have hs := congrArg Prod.snd (he j)
  rw [hj] at hs
  rcases j with (j | j) | j
  · change v i = centre (C.degree j) + x j at hs
    have hl : (2 : ℝ) ≤ C.degree j := by exact_mod_cast (C.degrees j).1
    unfold centre at hs
    linarith [P.nonneg j]
  · change v i = centre (C.degree j) - x j at hs
    have ht := E.lower i
    rw [abs_of_neg hn] at ht
    exact ⟨j, (mem_moving j).mpr (by linarith)⟩
  change v i = (j.val : ℝ) + 1 at hs
  linarith [Nat.cast_nonneg (α := ℝ) j.val]

end Parameters
end ClassicalFPP.SectionSeven
