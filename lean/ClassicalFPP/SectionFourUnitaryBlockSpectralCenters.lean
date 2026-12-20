import ClassicalFPP.UnitaryBlockData
import Mathlib.Analysis.Convex.Basic

/-! Convex spectral bounds descend to the actual nonempty block centres. -/

noncomputable section

namespace ClassicalFPP.SectionFour

/-- Each block centre is either an unmatched spectral coordinate or the
midpoint of a paired pair of spectral coordinates. -/
theorem unitaryBlock_center_mem_convex {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (k : Fin d.length) (δ : ℝ) (S : Set ℝ) (hS : Convex ℝ S)
    (hspectrum : ∀ x ∈ d.spectrum, x - δ ∈ S) :
    (d.block k).content - δ ∈ S := by
  by_cases hm : 0 < min (d.block k).topSize (d.block k).bottomSize
  · let i : Fin (min (d.block k).topSize (d.block k).bottomSize) := ⟨0, hm⟩
    have hp := hspectrum ((d.block k).content + (d.block k).exponent i)
      ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩
    have hn := hspectrum ((d.block k).content - (d.block k).exponent i)
      ⟨k, Or.inl ⟨i, Or.inr rfl⟩⟩
    have hmid := hS hp hn (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1 <;> simp only [smul_eq_mul] <;> ring
  · have hne : (d.block k).topSize ≠ (d.block k).bottomSize := by
      have hp := (hd.1 k).1
      omega
    exact hspectrum _ ⟨k, Or.inr ⟨hne, rfl⟩⟩

/-- If a translated block spectrum is high, its translated centre is high. -/
theorem unitaryBlock_center_high {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (δ h : ℝ) (hspectrum : ∀ x ∈ d.spectrum, h ≤ x - δ)
    (k : Fin d.length) : h ≤ (d.block k).content - δ :=
  unitaryBlock_center_mem_convex d hd k δ (Set.Ici h) (convex_Ici h) hspectrum

/-- An absolute bound on a translated block spectrum bounds its centre. -/
theorem unitaryBlock_center_abs_le {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (δ ℓ : ℝ) (hspectrum : ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ)
    (k : Fin d.length) : |(d.block k).content - δ| ≤ ℓ :=
  abs_le.mpr (unitaryBlock_center_mem_convex d hd k δ (Set.Icc (-ℓ) ℓ)
    (convex_Icc _ _) (fun x hx ↦ abs_le.mp (hspectrum x hx)))

end ClassicalFPP.SectionFour
