import ClassicalFPP.SectionThreeSpectral
import Mathlib.Tactic.Ring

/-! Section 8. The absolute spectrum of the residual quaternionic orthogonal factor. -/

noncomputable section
namespace ClassicalFPP.SectionEight

variable {ι : Type*}

/-- The two entries contributed by each reduced-norm exponent, together
with the possible unpaired entry. The parameter δ is 0 or 1. -/
def Spectrum (x : ι → ℝ) (δ t a : ℝ) : Prop :=
  (∃ i, a = x i + 1/2 ∨ a = |x i - 1/2|) ∨ (δ = 1 ∧ a = |t|)

/-- A terminal violation is tested on distinct coordinates, even when
the two values are equal. -/
structure Terminal (x : ι → ℝ) (δ t : ℝ) : Prop where
  same (i : ι) : 1 < (x i + 1/2) + |x i - 1/2|
  different (i j : ι) : i ≠ j → 1 < |x i - 1/2| + |x j - 1/2|
  unpaired (i : ι) : δ = 1 → 1 < |x i - 1/2| + |t|

/-- The inequalities required for the end and the two kinds of exchanges.
Only pairs on which the deformation varies are included. -/
structure Moving (x : ι → ℝ) (δ t : ℝ) (S : Set ι) : Prop where
  nonempty : S.Nonempty
  last (i : ι) : i ∈ S → 1/2 + δ - |t| < x i
  difference (i j : ι) : i ∈ S → j ∉ S → 2 < x i - x j
  sum (i j : ι) : i ∈ S → i ≠ j → 2 < x i + x j

variable {x : ι → ℝ} {δ t ℓ h : ℝ}

theorem high_pair {i : ι} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hminus : |x i - 1/2| ≤ ℓ ∨ h ≤ |x i - 1/2|) (hi : h ≤ x i + 1/2) :
    h + 1/2 ≤ x i := by
  have hp : 0 ≤ x i - 1/2 := by linarith
  rw [abs_of_nonneg hp] at hminus
  rcases hminus with h₀ | h₀ <;> linarith

/-- In an ordinary gap no pair straddles the gap. The entire upper
part moves and every moving difference exceeds two. -/
theorem moving_of_gap (hx : ∀ i, 0 ≤ x i) (hδ : δ ≤ 1) (ht : |t| ≤ 1/2)
    (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ) (hh : Spectrum x δ t h)
    (hsep : ∀ a, Spectrum x δ t a → a ≤ ℓ ∨ h ≤ a) :
    Moving x δ t {i | h ≤ x i + 1/2} := by
  have hi (i : ι) (h₀ : h ≤ x i + 1/2) : h + 1/2 ≤ x i :=
    high_pair (x := x) (i := i) hℓ hgap (hsep _ (.inl ⟨i, .inr rfl⟩)) h₀
  constructor
  · rcases hh with ⟨i, rfl | he⟩ | ⟨_, he⟩
    · exact ⟨i, show x i + 1/2 ≤ x i + 1/2 from le_rfl⟩
    · refine ⟨i, show h ≤ x i + 1/2 from ?_⟩
      rw [he]
      exact abs_le.mpr ⟨by linarith [hx i], by linarith⟩
    · exfalso
      linarith
  · intro i h₀
    linarith [hi i h₀, abs_nonneg t]
  · intro i j h₀ hj
    have hl := (hsep _ (.inl ⟨j, .inl rfl⟩)).resolve_right hj
    linarith [hi i h₀]
  · intro i j h₀ _
    rcases hsep _ (.inl ⟨j, .inl rfl⟩) with hl | hj
    · linarith [hi i h₀, hx j]
    · linarith [hi i h₀, hi j hj]

/-- For the terminal violation all exponents move. This includes a
single pair with no unpaired entry. -/
theorem moving_of_terminal [Nonempty ι]
    (hδ : δ = 0 ∨ δ = 1) (ht : Terminal x δ t) :
    Moving x δ t Set.univ := by
  have hp (i : ι) : 1/2 < x i := by
    by_contra! h
    have hi := ht.same i
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
    linarith
  constructor
  · exact Set.univ_nonempty
  · intro i _
    rcases hδ with rfl | hd
    · linarith [hp i, abs_nonneg t]
    · have h := ht.unpaired i hd
      rw [abs_of_pos (sub_pos.mpr (hp i))] at h
      linarith
  · exact fun _ j _ hj ↦ (hj (Set.mem_univ j)).elim
  · intro i j _ hij
    have h := ht.different i j hij
    rw [abs_of_pos (sub_pos.mpr (hp i)), abs_of_pos (sub_pos.mpr (hp j))] at h
    linarith

end ClassicalFPP.SectionEight
