import ClassicalFPP.UnitaryBlockData
import ClassicalFPP.SectionFourContentChainGrading

/-! A unitary datum enumerating one actual content component is fundamental. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- Exact membership and coverage of one content component imply the
fundamental-chain condition; this condition is not assumed separately. -/
theorem unitaryDatum_isFundamental_of_chain_fibre {p q : ℕ}
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (hne : 0 < d.length)
    (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (δ a : ℝ)
    (hmem : ∀ k, (d.block k).content - δ ∈ A)
    (hgrade : ∀ k, contentChainStep A ((d.block k).content - δ) = a)
    (hcover : ∀ x ∈ A, contentChainStep A x = a →
      ∃ k, (d.block k).content - δ = x) : d.IsFundamental := by
  refine ⟨hne, fun i j hij ↦ ?_⟩
  have hij' : i < j := by change i.val < j.val; omega
  have hcentres := hd.2.1 hij'
  have hgap := contentChainStep_fibre_gap A hA (hmem i) (hmem j)
    (show (d.block i).content - δ < (d.block j).content - δ by linarith)
    ((hgrade i).trans (hgrade j).symm) ?_
  · linarith
  · intro x hx hxa hix hxj
    obtain ⟨k, hk⟩ := hcover x hx (hxa.trans (hgrade i))
    have hik : i < k := hd.2.1.lt_iff_lt.mp (by linarith)
    have hkj : k < j := hd.2.1.lt_iff_lt.mp (by linarith)
    change i.val < k.val at hik
    change k.val < j.val at hkj
    omega

end ClassicalFPP.SectionFour
