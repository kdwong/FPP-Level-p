import ClassicalFPP.SectionEightAxisBlocks

/-! The at most one unpaired coordinate contributes no alternating block. -/
noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2100
namespace ClassicalFPP.SectionEight.Areas
variable {n r δ : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable (hd : n = 2*r + δ) (hδ : δ ≤ 1)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i

include hδ in
theorem alternating_zero_on_planes (X : M) (hx : ∀ i j, X i j = -X j i)
    (hz : ∀ k i, X k (a i) = 0 ∧ X k (b i) = 0) : X = 0 := by
  have h (k i : Fin n) (hi : i.val / 2 < r) : X k i = 0 := by
    let j : Fin r := ⟨i.val/2,hi⟩
    have he : i = a j ∨ i = b j := (on_plane_iff hd j i).mp rfl
    rcases he with he|he
    · rw [he]; exact (hz _ _).1
    rw [he]; exact (hz _ _).2
  ext i j
  change X i j = 0
  by_cases hj : j.val / 2 < r
  · exact h _ _ hj
  by_cases hi : i.val / 2 < r
  · rw [hx,h _ _ hi,neg_zero]
  have he : i = j := Fin.ext (by omega)
  subst j
  linear_combination hx i i / 2

include hδ in
theorem axes_blocks_zero (X Y : M)
    (hx : ∀ i j, X i j = -X j i) (hy : ∀ i j, Y i j = -Y j i)
    (h : ∀ i, (basic (a i) (b i)).val * Y = -(X * (basic (a i) (b i)).val))
    (hz : ∀ i, X (a i) (b i) = 0) : X = 0 ∧ Y = 0 := by
  have he (k : Fin n) (i : Fin r) :=
    plane_entries_zero X Y hx _ _ (planeFirst_ne_planeSecond hd i) (h i) (hz i) k
  refine ⟨alternating_zero_on_planes hd hδ X hx
    (fun k i ↦ ⟨(he k i).1,(he k i).2.1⟩),alternating_zero_on_planes hd hδ Y hy ?_⟩
  intro k i
  obtain ⟨h₁,h₂⟩ := (he k i).2.2
  exact ⟨by rw [hy,h₁,neg_zero],by rw [hy,h₂,neg_zero]⟩

end ClassicalFPP.SectionEight.Areas
