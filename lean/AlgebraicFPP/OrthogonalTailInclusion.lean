import ClassicalFPP.SectionSevenTailAxis
import AlgebraicFPP.OrthogonalAxisScale

/-! The paired axes belonging to the tails of two rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven

variable {a b r t ε δ : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J₁" => OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp₁" => orthogonalCompactOpposite (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "col" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "col₁" => orthogonalRowColor (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "len" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "len₁" => signatureLength (Fin ε) (Fin r) (Fin δ) (Fin t)

private theorem sum_inj {I J₀ K L : Type} {f : I → K} {g : J₀ → L}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  rintro (i|i) (k|k) h
  · exact congrArg Sum.inl (hf (Sum.inl.inj h))
  · cases h
  · cases h
  exact congrArg Sum.inr (hg (Sum.inr.inj h))

theorem tailIndex_inj : Function.Injective (tailIndex hr) := by
  intro i k h
  exact Fin.ext (Nat.add_left_cancel (show a - r + i.val = a - r + k.val from congrArg Fin.val h))

theorem tailIndex_range (i : Fin a) : i ∈ Set.range (tailIndex hr) ↔ a - r ≤ i.val := by
  constructor
  · rintro ⟨k,rfl⟩
    exact Nat.le_add_right _ _
  intro h
  exact ⟨⟨i.val - (a-r),by omega⟩, Fin.ext (Nat.add_sub_of_le h)⟩

theorem tailAxis_inj : Function.Injective (tailAxis (ε := ε) hr) :=
  sum_inj Function.injective_id (sum_inj (tailIndex_inj hr) (tailIndex_inj hr))

def tailAxes : (J₁) → (J) := Sum.map (tailAxis hr) (tailAxis ht)

local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht

theorem tailAxes_inj : Function.Injective (j₀) :=
  sum_inj (tailAxis_inj hr) (tailAxis_inj ht)

theorem tailAxes_opposite (i : J₁) : (j₀) ((opp₁) i) = (opp) ((j₀) i) := by
  rcases i with (i|i|i)|(i|i|i) <;> rfl

theorem tailAxes_color (i : J₁) : (col) ((j₀) i) = (col₁) i := by
  cases i <;> rfl

theorem tailAxes_length (i : J₁) : (len) ((j₀) i) = (len₁) i := by
  rcases i with (i|i|i)|(i|i|i) <;> rfl

end ClassicalFPP.SectionSeven
