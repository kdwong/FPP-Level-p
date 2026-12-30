import AlgebraicFPP.PositiveInterval
import ClassicalFPP.SectionSevenChains

/-! The determinant exponent is integral in the orthogonal case
and belongs to one half plus the integers on the genuine cover. -/

noncomputable section

open scoped Classical
open ClassicalFPP.SectionFour (unitaryTopSite unitaryBottomSite)
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace ClassicalFPP.SectionSix

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b} {t u : ℝ}

private theorem shift_integer (m n i : ℕ) (x : ℝ) (h : ∃ z : ℤ, x = z)
    (hs : (m : ℝ) = x + n - 1 - 2 * i + u) : ∃ k : ℤ, u = (k : ℝ) := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨(m : ℤ) - z - n + 1 + 2 * i,?_⟩
  push_cast
  linarith only [hs]

theorem PositiveInterval.character_lattice
    (U : PositiveInterval α β ε δ t l r)
    {d : UnitaryBlockDatum p q} (hv : d.IsValid) (hf : d.IsFundamental)
    (ht : ∀ i, (site α ε (l i) : ℝ) = unitaryTopSite d.lowestWeight i + u)
    (hb : ∀ j, (site β δ (r j) : ℝ) = unitaryBottomSite d.lowestWeight j + u) :
    ∃ k : ℤ, U.character u = (k : ℝ) + t := by
  have hw := hv.2.2.2.2.2.2
  have hu : ∃ k : ℤ, u = (k : ℝ) := by
    by_cases hp : 0 < p
    · let i : Fin p := ⟨0,hp⟩
      exact shift_integer (site α ε (l i)) p i.val _ (hw.2.2.1 i) (ht i)
    by_cases hq : 0 < q
    · let j : Fin q := ⟨0,hq⟩
      exact shift_integer (site β δ (r j)) q j.val _ (hw.2.2.2 j) (hb j)
    let m : Fin d.length := ⟨0,hf.1⟩
    have hx : (d.block m).topSize ≤ p := by
      rw [← hv.2.2.1 m]
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin p)) (fun i ↦ d.topBlock i = m)
    have hy : (d.block m).bottomSize ≤ q := by
      rw [← hv.2.2.2.1 m]
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun j ↦ d.bottomBlock j = m)
    have := (hv.1 m).1
    omega
  obtain ⟨k,rfl⟩ := hu
  refine ⟨k - (2 * ((planesBelow U.x : ℤ) + planesBelow U.y) +
    ((p : ℤ) + q - 1) + ε + δ),?_⟩
  unfold character intervalTranslation
  push_cast
  ring

end ClassicalFPP.SectionSix
