import AlgebraicFPP.Symplectic.SplitFibreMultiplicity
import AlgebraicFPP.Symplectic.SplitBlockDatum
import AlgebraicFPP.UnitarySlotSpectrum
import ClassicalFPP.SectionFourRawContentDatum

/-! The reflection symmetry on a single original content level is sufficient to construct
the corresponding part of the real fine Cartan. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionFour.RealFineSupport
open SectionSix SectionFive.SiegelBlocks

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "δ" => contentLevelDelta (c) a
local notation "e" => signedLevelIndex (c) a ha

include hμ ha in
theorem fibre_of_reflection (v : Fin n → ℝ)
    (hs : SymmetricDifferences (fun i ↦ |c i|) (signedExcess (c) v))
    (hlevel : ∃ i, |c i| = a) :
    ∃ d, RealizesFibre (c) v a d := by
  obtain ⟨d,hd,hw,hlabel⟩ :=
    signed_level_datum μ hμ id monotone_id (fun _ ↦ rfl) a ha v hs
  obtain ⟨i,hi⟩ := hlevel
  obtain ⟨x,_⟩ := (signedLevelIndex_range (c) a ha i).mpr hi
  let k := Sum.elim d.topBlock d.bottomBlock x
  have hl := rawContentDatum_length_eq_one μ hμ a ha d hd hw k
  have hb := rawContentDatum_content μ hμ a ha d hd hw
  have he (j) : |c ((e) j)| = a :=
    (signedLevelIndex_range (c) a ha _).mp ⟨j,rfl⟩
  obtain ⟨L⟩ := d.slot_labels (δ) (fun i ↦ |c i|) (fun i ↦ (signedPair (c) v i).2)
    hd (e) (e).injective
    (fun j u hu ↦ (signedLevelIndex_range (c) a ha u).mpr (hu.trans (he j)))
    (fun j ↦ by rw [hb,add_sub_cancel_right]; exact he j)
    hlabel
  refine ⟨atContent a ha (d.block k) (hd.1 k),rfl,?_,
    signed_at_content (c) v a ha (d.block k) (hd.1 k) (δ) (hb k) (L.spectrum hd k)⟩
  obtain ⟨ht,hb'⟩ := single_datum_sizes d hd k hl
  rw [atContent_compact,ht,hb',compact_fibre (c) a ha]
  rfl

end ClassicalFPP.SectionFour.RealFineSupport
