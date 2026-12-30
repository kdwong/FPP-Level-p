import AlgebraicFPP.SpinContents
import ClassicalFPP.SectionSevenSites

/-! Compact centres and the two coordinates of each plane at the mixed cut. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}

theorem odd_content (i : Fin b) :
    spinContent β α 1 0 i = content (diagram α β) 0 (site β 1 i) := by
  norm_num [spinContent, rowContent, diagram]

theorem even_content (i : Fin a) :
    spinContent α β 0 1 i = content (diagram α β) 0 (site α 0 i) := by
  rw [spinContent, rowContent_swap β α]
  norm_num [diagram]

namespace Cut
variable (C : Cut α β)

theorem degree_content (i : Fin (rank α β)) :
    spinContent α β 0 1 (tailIndex C.size i) = centre (C.degree i) := by
  rw [even_content]
  obtain ⟨_, _, _, h, _⟩ := C.pair i
  exact h

include C in
theorem half_retained {j : Fin b} (hj : β j = 0) :
    site β 1 j ∈ retainedSites β α 1 0 := by
  have h := (SectionFive.zero_iff_tail C.odd j).mp hj
  change b - zeroLength β ≤ j.val at h
  refine Multiset.mem_filter.mpr ⟨site_mem_sites β α _, ?_⟩
  have := j.isLt
  unfold site
  omega

end Cut

end ClassicalFPP.SectionSeven
