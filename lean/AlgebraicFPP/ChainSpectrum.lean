import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeSignatureTransfer
import Mathlib.Data.Finset.Sort

noncomputable section

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The signed spectrum includes the central entry of every unmatched row. -/
theorem finite_signed_spectrum : d.spectrum.Finite := by
  let S (k : Fin d.length) := insert (d.block k).content
    (Set.range (fun i ↦ (d.block k).content + (d.block k).exponent i) ∪
     Set.range (fun i ↦ (d.block k).content - (d.block k).exponent i))
  have hf : (⋃ k, S k).Finite := Set.finite_iUnion fun _ ↦
    ((Set.finite_range _).union (Set.finite_range _)).insert _
  apply hf.subset
  rintro x ⟨k,hk⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k,?_⟩
  rcases hk with ⟨i,hi|hi⟩ | ⟨_,hc⟩
  · exact Or.inr (Or.inl ⟨i,hi.symm⟩)
  · exact Or.inr (Or.inr ⟨i,hi.symm⟩)
  · exact Or.inl hc

/-- Ordering the distinct coordinates suffices for the gap test. -/
theorem ordered_signed_spectrum (hne : d.spectrum.Nonempty) :
    ∃ n : ℕ, ∃ s : Fin (n + 1) → ℝ, StrictMono s ∧
      ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x := by
  classical
  let T := d.finite_signed_spectrum.toFinset
  have ht : (T : Set ℝ) = d.spectrum := Set.Finite.coe_toFinset _
  have hT : 0 < T.card := Finset.card_pos.mpr (by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,show x ∈ (T : Set ℝ) from ht.symm ▸ hx⟩)
  have he : T.card = T.card - 1 + 1 := by omega
  refine ⟨_,T.orderEmbOfFin he,(T.orderEmbOfFin he).strictMono,fun x ↦ ?_⟩
  change x ∈ d.spectrum ↔ x ∈ Set.range (T.orderEmbOfFin he)
  rw [T.range_orderEmbOfFin he,ht]

end ClassicalFPP.UnitaryBlockDatum
