import AlgebraicFPP.SpinPlaneCoordinates
import ClassicalFPP.SectionSixContentMultiplicity

/-! Multiplicities in the odd half-spin string at the mixed cut. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionSeven.Cut

variable {a b : ℕ} {α : Weight a} {β : Weight b} (C : Cut α β)

/-- In increasing site order the odd partner has position given by
the original pair enumeration, even when the two sites coincide. -/
theorem position_content (i : Fin (rank α β)) :
    content (diagram α β) 0 (oddSite (C.position i)) = centre (C.degree i.rev) := by
  obtain ⟨B,hB,hpair,_,hc⟩ := C.pair i.rev
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hB
  have h := C.retained i.rev
  have hz : β z = 0 := by
    apply (SectionFive.zero_iff_tail C.odd z).mpr
    change b - zeroLength β ≤ z.val
    simp only [site] at hpair h
    omega
  obtain ⟨_,hp,hx,_⟩ := C.positions.2 i
  have eq : site β 1 z = oddSite (C.position i) := by
    rw [site, hz]
    simp only [site, hz] at hpair
    unfold site at hx
    unfold oddSite at hx ⊢
    omega
  rw [← eq]
  exact hc

/-- The odd tail contributes one copy of each plane centre and one
copy of each integer in the fixed string. -/
theorem odd_tail_sum (f : ℝ → ℕ) :
    (∑ i : Fin (zeroLength β), f (spinContent β α 1 0 (tailIndex (SectionFive.zeroLength_le β) i))) =
      (∑ i, f (centre (C.degree i))) + ∑ j : Fin (multiplicity α β), f (j.val + (1 : ℝ)) := by
  let u := zeroLength β
  let r := rank α β
  let m := multiplicity α β
  let g (t : ℕ) := f (content (diagram α β) 0 (2 * t + 1))
  have he : 0 + r + m = u := by
    unfold r m u multiplicity
    have := C.fit
    omega
  have hb (i : Fin r) : 1 ≤ C.position i ∧ C.position i ≤ u - 0 := by
    have := (C.positions.2 i).1
    have hi := i.isLt
    change i.val < r at hi
    change i.val + 1 ≤ C.position i ∧ C.position i ≤ i.val + 1 + m at this
    omega
  obtain ⟨E,hE⟩ := C.unmatched
  have hsum := sum_first_positions he C.position C.positions.1.injective hb E
    (fun i ↦ f (spinContent β α 1 0 (tailIndex (SectionFive.zeroLength_le β) i))) g
    (by
      intro i
      have hz : tailWeight β (SectionFive.zeroLength_le β) = 0 := SectionFive.zero_tailWeight C.odd
      rw [odd_content, ← tailWeight_site, hz]
      simp only [g, site, Pi.zero_apply, zero_add, u, zeroLength])
  rw [hsum]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
  · exact Fintype.sum_equiv Fin.revPerm _ _
      (fun i ↦ congrArg f (C.position_content i))
  · exact congrArg f (hE j)

end ClassicalFPP.SectionSeven.Cut
