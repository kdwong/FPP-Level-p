import ClassicalFPP.SectionFourContentLevelBlockContents
import ClassicalFPP.SectionFourContentChainUnitaryFundamental

/-! A nonempty unitary datum on one original content fibre has one block. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (signedContent μ) a).card
    (contentLevelIndexSet (signedContent μ) (-a)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
include hμ ha hd hlocal

/-- The raw chosen-level datum has exactly the original content plus
the proved common translation, on every block. -/
theorem rawContentDatum_content (k : Fin d.length) :
    (d.block k).content = a + contentLevelDelta c a := by
  rcases unitaryDatum_block_has_row d hd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have he := contentLevelBlockContent_top_eq μ hμ id monotone_id (fun _ ↦ rfl)
      a ha d hd hlocal i
    have hl : c (contentLevelIndex c a i) = a := contentLevelIndex_level c a i
    change (d.block (d.topBlock i)).content - contentLevelDelta c a =
      c (contentLevelIndex c a i) at he
    rw [hl] at he
    linarith
  · have he := contentLevelBlockContent_bottom_eq μ hμ id monotone_id (fun _ ↦ rfl)
      a ha d hd hlocal j
    have hl : c (contentNegativeLevelIndex c a j) = -a := contentNegativeLevelIndex_level c a j
    change (d.block (d.bottomBlock j)).content - contentLevelDelta c a =
      -c (contentNegativeLevelIndex c a j) at he
    rw [hl] at he
    linarith

/-- A valid raw-content datum with a chosen block consists of one block;
isolated-block signature theorems therefore require no extra length premise. -/
theorem rawContentDatum_length_eq_one (k : Fin d.length) : d.length = 1 := by
  have hle : d.length ≤ 1 := by
    by_contra! hn
    let i : Fin d.length := ⟨0, by omega⟩
    let j : Fin d.length := ⟨1, hn⟩
    have hlt := hd.2.1 (show i < j from by change (0 : ℕ) < 1; omega)
    change (d.block i).content < (d.block j).content at hlt
    rw [rawContentDatum_content μ hμ a ha d hd hlocal i,
      rawContentDatum_content μ hμ a ha d hd hlocal j] at hlt
    exact (lt_irrefl _) hlt
  have hk := k.isLt
  omega

/-- An unmatched coordinate would itself be a spectral point in the
forbidden interval. Every raw-content block inside the gap is balanced. -/
theorem rawContentDatum_balanced_of_interior (k : Fin d.length)
    {ℓ h : ℝ} (hl : ℓ < a) (hh : a < h)
    (hgap : d.AvoidsGap (ℓ + contentLevelDelta c a) (h + contentLevelDelta c a)) :
    (d.block k).topSize = (d.block k).bottomSize := by
  by_contra hne
  have hx : (d.block k).content ∈ d.spectrum := ⟨k, Or.inr ⟨hne, rfl⟩⟩
  have he := rawContentDatum_content μ hμ a ha d hd hlocal k
  rcases hgap.2 _ hx with hlo | hhi <;> linarith

end ClassicalFPP.SectionFour
