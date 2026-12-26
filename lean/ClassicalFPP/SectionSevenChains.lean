import ClassicalFPP.SectionSevenBoundary
import ClassicalFPP.SectionSevenReduction
import ClassicalFPP.SectionSixPositiveChains

/-! The positive unitary factors on the full orthogonal Cartan. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option quotPrecheck false
open ClassicalFPP.SectionSix
namespace ClassicalFPP.SectionSeven

/-- An exposed odd half on one of the two rows. -/
def Exposed {a b : ℕ} (α : Weight a) (β : Weight b) (ε δ : ℕ) : Prop :=
  (ε = 1 ∧ 0 < zeroLength α) ∨ (δ = 1 ∧ 0 < zeroLength β)

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

def contents (α : Weight a) (β : Weight b) (ε δ : ℕ) : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim (spinContent α β ε δ) (spinContent β α δ ε)) (fun _ ↦ 0)

/-- A positive fundamental chain with its selected unitary module.
The shift s compares the two infinitesimal characters. -/
structure Chain (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (v : FullIndex a b ε δ → ℝ) where
  p : ℕ
  q : ℕ
  d : UnitaryBlockDatum p q
  valid : d.IsValid
  fundamental : d.IsFundamental
  s : ℝ
  rows : Position α β ε δ d s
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

attribute [instance] Chain.ring Chain.hopf Chain.lie Chain.algebra

variable {v : FullIndex a b ε δ → ℝ}
local notation "c₀" => contents α β ε δ

theorem exposed_of_blocked (hp : ∀ i, 0 < (c₀) i) (T : Chain α β ε δ v)
    {r k} (hr : T.rows.blocked r k) : Exposed α β ε δ ∧ ε + δ = 1 := by
  have parity : ε = 0 ∨ δ = 0 := by
    by_contra! h
    exact lt_irrefl (0 : ℝ) (hp (.inr (⟨0, Nat.pos_of_ne_zero h.1⟩, ⟨0, Nat.pos_of_ne_zero h.2⟩)))
  cases r
  · obtain ⟨j, _, hj⟩ := hr
    rcases hj.wall with ⟨_, he, hz⟩ | ⟨l, _, _, hz⟩
    · refine ⟨Or.inr ⟨he, ?_⟩, by omega⟩
      exact Finset.card_pos.mpr ⟨T.rows.bottom j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_one_iff.mpr hz⟩⟩
    exact ((hp (.inl (.inr l))).ne hz.symm).elim
  obtain ⟨i, _, hi⟩ := hr
  rcases hi.wall with ⟨_, he, hz⟩ | ⟨l, _, _, hz⟩
  · refine ⟨Or.inl ⟨he, ?_⟩, by omega⟩
    exact Finset.card_pos.mpr ⟨T.rows.top i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_one_iff.mpr hz⟩⟩
  exact ((hp (.inl (.inl l))).ne hz.symm).elim

namespace Chain
variable (T : Chain α β ε δ v)

/-- Both coordinates must belong to the given chain. -/
def Contains (i : FullIndex a b ε δ) : Prop :=
  (∃ k, (c₀) i = (T.d.block k).content - T.s) ∧ v i + T.s ∈ T.d.spectrum

theorem unblocked (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hp : ∀ i, 0 < (c₀) i) (large : ε + δ = 1 → Exposed α β ε δ → ∀ i, 1 < |v i|)
    (excl : (T.rows.boundary hε hδ hα hβ T.valid).OnlyBlocked T.F T.H)
    (r k) : ¬ T.rows.blocked r k := by
  intro obs
  obtain ⟨wall, parity⟩ := exposed_of_blocked hp T obs
  have bound := large parity wall
  have hn : (Finset.univ : Finset (FullIndex a b ε δ)).Nonempty := by
    cases r
    · obtain ⟨j, _⟩ := obs
      exact ⟨.inl (.inr (T.rows.bottom j)), Finset.mem_univ _⟩
    obtain ⟨i, _⟩ := obs
    exact ⟨.inl (.inl (T.rows.top i)), Finset.mem_univ _⟩
  obtain ⟨j, _, least⟩ := Finset.exists_min_image _ (fun i ↦ |v i|) hn
  have big := bound j
  have avoid : T.d.AvoidsGap (T.s - |v j|) (T.s + |v j|) := by
    refine ⟨by linarith, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := T.spectrum x hx
    have h := least i (Finset.mem_univ _)
    rw [hi] at h
    rcases le_abs.mp h with h | h
    · exact Or.inr (by linarith)
    exact Or.inl (by linarith)
  let W := T.rows.boundary hε hδ hα hβ T.valid
  have small := W.small r k obs
  exact LowerBoundary.no_interior T.unitary T.valid T.normalized excl avoid
    (fun t u h hrect ↦ by linarith [W.rectangle t u h hrect])
    (k := k) (by linarith [T.rows.positive k]) (by linarith)

end Chain

/-- Separate all positive coordinates by applying the unitary argument
to their respective chains. The chains need not have the same ranks or
the same integral determinant translation. -/
theorem positive_estimates_of_chains {m : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) (hd : m % 2 = (ε + δ) % 2)
    (chains : ∀ i, 0 < (c₀) i → ∃ T : Chain α β ε δ v,
      T.Contains i ∧ (T.rows.boundary hε hδ hα hβ T.valid).OnlyBlocked T.F T.H) :
    ChainEstimates m (c₀) v (Exposed α β ε δ) := by
  refine ⟨?_, ?_⟩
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
  intro hp _ _ large i
  obtain ⟨T, ⟨_, hx⟩, excl⟩ := chains i (hp i)
  have ok := T.unblocked hε hδ hα hβ hp (fun h ↦ large (by omega)) excl
  exact chain_steps T.unitary T.valid T.fundamental T.normalized
    (fun ε i j hw ↦ ok _ _ (excl ε i j hw)) T.rows.positive T.spectrum i hx

end ClassicalFPP.SectionSeven
