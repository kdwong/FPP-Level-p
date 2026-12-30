import ClassicalFPP.SectionEightContract
import ClassicalFPP.SectionEightSeparation

/-! The absolute spectrum on the specific interval selected from the compact weight. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionEight
namespace Longest
variable {I : Type} [Fintype I] {S : Sites I} {d r δ : ℕ} {t : ℤ}

def height (S : Sites I) (d : ℕ) (i : I) := |contract d (S.signedContent i)|

omit [Fintype I] in
theorem twist_bound (L : Longest S d t) : |(t : ℝ)/2| ≤ 1/2 := by
  have hl : (-1:ℝ) ≤ t := by exact_mod_cast L.bound.1
  have hh : (t:ℝ) ≤ 1 := by exact_mod_cast L.bound.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [Fintype I] in
theorem short_twist (L : Longest S d t) (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d)
    (hδ : δ ≤ 1) (hr : r = 0) : (t:ℝ)/2 = 0 := by
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  simp [L.short (by omega)]

/-- The enumeration records multiplicities and does not prescribe an ordering
of the roots in the selected infinitesimal character. -/
def spectrum (L : Longest S d t) {v : I → ℝ} {x : Fin r → ℝ}
    (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) (hδ : δ ≤ 1) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ j, |v (L.index (e j))| = entry x δ ((t:ℝ)/2) j) :
    ResidualCoordinates (height S d) v x δ ((t:ℝ)/2) where
  parity := hδ
  twist := L.twist_bound
  short := L.short_twist e hδ
  nonnegative := hx
  content _ := abs_nonneg _
  incl := ⟨fun j ↦ L.index (e j),L.injective.comp e.injective⟩
  absolute := h
  zero := by
    intro i hi
    obtain ⟨j,rfl⟩ := (L.contracted_iff i).mp (abs_eq_zero.mp hi)
    exact ⟨e.symm j,congrArg L.index (e.apply_symm_apply _)⟩

theorem length (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) : d = 2*r + δ := by
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  omega

end Longest
end ClassicalFPP.SectionEight
