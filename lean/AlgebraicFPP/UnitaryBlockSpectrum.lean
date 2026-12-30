import AlgebraicFPP.SymmetricPlanes
import ClassicalFPP.UnitaryBlockData

/-! The complete infinitesimal spectrum at one compact content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J]

/-- A unitary block at compact content b.content - s contributes a
pair of opposite differences for each of its split exponents and a
single zero difference if the two row lengths are unequal. -/
def BlockSpectrum (c v : J → ℝ) (b : UnitaryBlock) (s : ℝ) : Prop :=
  ∀ g : ℝ → ℕ,
    (∑ j, if c j = b.content - s then g (v j - c j) else 0) =
      (∑ i, (g (b.exponent i) + g (-b.exponent i))) +
        if b.topSize = b.bottomSize then 0 else g 0

variable {c v : J → ℝ} {b : UnitaryBlock} {s : ℝ}

theorem BlockSpectrum.symmetry (h : BlockSpectrum c v b s) (g : ℝ → ℕ) :
    (∑ j, if c j = b.content - s then g (v j - c j) else 0) =
      ∑ j, if c j = b.content - s then g (-(v j - c j)) else 0 := by
  rw [h g, h (fun t ↦ g (-t))]
  simp only [neg_neg,neg_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ add_comm _ _)

theorem BlockSpectrum.entry (h : BlockSpectrum c v b s) (i : J)
    (hi : c i = b.content - s) :
    (∃ t, v i + s = b.content + b.exponent t ∨ v i + s = b.content - b.exponent t) ∨
      (b.topSize ≠ b.bottomSize ∧ v i + s = b.content) := by
  let g (z : ℝ) : ℕ := if z = v i - c i then 1 else 0
  have hp : 0 < ∑ j, if c j = b.content - s then g (v j - c j) else 0 := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i,Finset.mem_univ _,?_⟩
    simp [g,hi]
  rw [h] at hp
  by_contra hn
  have hne (t) : g (b.exponent t) + g (-b.exponent t) = 0 := by
    have hu : b.exponent t ≠ v i - c i := fun he ↦ hn (.inl ⟨t,.inl (by linarith)⟩)
    have hl : -b.exponent t ≠ v i - c i := fun he ↦ hn (.inl ⟨t,.inr (by linarith)⟩)
    simp [g,hu,hl]
  have hz : (if b.topSize = b.bottomSize then 0 else g 0) = 0 := by
    split
    · rfl
    · rename_i hneq
      exact if_neg (fun he ↦ hn (.inr ⟨hneq,by linarith⟩))
  simp only [hne,Finset.sum_const_zero,hz,add_zero,lt_self_iff_false] at hp

/-- The unitary classification at each positive compact content implies
the simultaneous symmetry of all those blocks, with multiplicities. -/
theorem symmetric_differences_of_blocks (hn : ∀ j, 0 ≤ c j)
    (blocks : ∀ i, 0 < c i → ∃ (b : UnitaryBlock) (s : ℝ),
      c i = b.content - s ∧ BlockSpectrum c v b s) :
    SymmetricDifferences c (fun j ↦ v j - c j) := by
  intro F hF
  have hr (i : J) (hi : i ∈ Finset.univ) : c i ∈ Finset.univ.image c :=
    Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hr (fun j ↦ F (c j) (v j - c j)),
      ← Finset.sum_fiberwise_of_maps_to hr (fun j ↦ F (c j) (-(v j - c j)))]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  have eq (g : ℝ → ℝ → ℕ) :
      (∑ j with c j = c i, g (c j) (v j - c j)) =
        ∑ j, if c j = c i then g (c i) (v j - c j) else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [eq F,eq (fun x t ↦ F x (-t))]
  rcases (hn i).eq_or_lt with h | h
  · simp [← h,hF]
  obtain ⟨b,s,he,hb⟩ := blocks i h
  rw [he]
  exact hb.symmetry (F (b.content - s))

end ClassicalFPP.SectionSix
