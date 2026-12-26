import ClassicalFPP.SectionSixChainBoundary
import ClassicalFPP.SectionSixChainSteps

/-! The positive unitary factors on the full orthogonal Cartan. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSix

abbrev FullIndex (a b ε δ : ℕ) := (Fin a ⊕ Fin b) ⊕ Fin ε × Fin δ

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

def integralContents (α : Weight a) (β : Weight b) (ε δ : ℕ) : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0)) (fun _ ↦ 0)

/-- A positive fundamental chain with its selected unitary module.
The shift s compares the two infinitesimal characters. -/
structure PositiveChain (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (v : FullIndex a b ε δ → ℝ) where
  p : ℕ
  q : ℕ
  d : UnitaryBlockDatum p q
  valid : d.IsValid
  fundamental : d.IsFundamental
  s : ℝ
  rows : ChainPosition α β ε δ d s
  spectrum : ∀ x ∈ d.spectrum, ∃ i, v i = x - s
  A : Type
  g : Type
  [ring : CommRing A]
  [hopf : HopfAlgebra ℝ A]
  [lie : LieRing g]
  [algebra : LieAlgebra ℂ g]
  pair : PairCoordinates (ℂ ⊗[ℝ] A) g
  F : UnitarySignatureContext pair p q
  unitary : F.UnitaryInputs
  H : (F.representation d).InvariantHermitianForm F.conjugation
  normalized : F.Normalized d H

attribute [instance] PositiveChain.ring PositiveChain.hopf PositiveChain.lie PositiveChain.algebra

variable {v : FullIndex a b ε δ → ℝ}
local notation "c₀" => integralContents α β ε δ

namespace PositiveChain
variable (T : PositiveChain α β ε δ v)

/-- Both coordinates must belong to the given chain. -/
def Contains (i : FullIndex a b ε δ) : Prop :=
  (∃ k, (c₀) i = (T.d.block k).content - T.s) ∧ v i + T.s ∈ T.d.spectrum

theorem unblocked (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hp : ∀ i, 0 < (c₀) i) (hh : ε + δ = 1 → ∀ i, (c₀) i ≠ 1 / 2)
    (r k) : ¬ T.rows.blocked r k := by
  intro h
  cases r
  · obtain ⟨j, _, obs⟩ := h
    rcases obs.site_cases hδ with ⟨_, h₁, h₂, _, hc⟩ | ⟨l, _, hz⟩
    · exact hh (by omega) (.inl (.inr (T.rows.bottom j))) hc
    exact (hp (.inl (.inr l))).ne hz.symm
  obtain ⟨i, _, obs⟩ := h
  rcases obs.site_cases hε with ⟨_, h₁, h₂, _, hc⟩ | ⟨l, _, hz⟩
  · exact hh (by omega) (.inl (.inl (T.rows.top i))) hc
  exact (hp (.inl (.inl l))).ne hz.symm

end PositiveChain

/-- Separate all positive coordinates by applying the unitary argument
to their respective chains. The chains need not have the same ranks or
the same integral determinant translation. -/
theorem positive_estimates_of_chains {m : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hd : m % 2 = (ε + δ) % 2)
    (chains : ∀ i, 0 < (c₀) i → ∃ T : PositiveChain α β ε δ v,
      T.Contains i ∧ (T.rows.boundary hε hδ hα hβ T.valid).OnlyBlocked T.F T.H) :
    IntegralDatum.PositiveEstimates m (c₀) v := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ h gap i hi
    obtain ⟨T, ⟨⟨k, hk⟩, hx⟩, excl⟩ := chains i hi
    have avoid (x) (hx : x ∈ T.d.spectrum) : |x - T.s| ≤ ℓ ∨ h ≤ |x - T.s| := by
      obtain ⟨j, hj⟩ := T.spectrum x hx
      rw [← hj]
      exact gap.separates _ (Set.mem_range_self j)
    rcases LowerBoundary.ordinary T.unitary T.valid T.fundamental T.normalized excl
      gap.nonneg gap.width T.rows.positive avoid with ⟨low, hl⟩ | ⟨high, hu⟩
    · refine ⟨fun ht ↦ by linarith [low k, gap.width], fun _ ↦ ?_⟩
      simpa only [add_sub_cancel_right] using hl _ hx
    exact ⟨fun _ ↦ by simpa only [add_sub_cancel_right] using hu _ hx,
      fun ht ↦ by linarith [high k]⟩
  · intro hm ht i he
    have mixed : ε + δ = 1 := by omega
    have hi : 0 < (c₀) i := by rw [he]; norm_num
    obtain ⟨T, ⟨⟨k, hk⟩, _⟩, excl⟩ := chains i hi
    obtain ⟨j, _, least⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |v j|) ⟨i, Finset.mem_univ _⟩
    have avoid (x) (hx : x ∈ T.d.spectrum) : |v j| ≤ |x - T.s| := by
      obtain ⟨l, hl⟩ := T.spectrum x hx
      rw [← hl]
      exact least l (Finset.mem_univ _)
    exact LowerBoundary.terminal_half T.unitary T.valid T.normalized excl (ht j) avoid
      (fun r l h rect ↦ (T.rows.blocked_rectangle hε hδ hα hβ T.valid r l h rect).2 mixed)
      k (hk.symm.trans he)
  intro hp half i
  obtain ⟨T, ⟨_, hx⟩, excl⟩ := chains i (hp i)
  have ok := T.unblocked hε hδ hp (fun h ↦ half (by omega))
  exact chain_steps T.unitary T.valid T.fundamental T.normalized
    (fun ε i j hw ↦ ok _ _ (excl ε i j hw)) T.rows.positive T.spectrum i hx

end ClassicalFPP.SectionSix
