import AlgebraicFPP.PositivePlaneLabels

/-! Lower and equal multiplicities of translated positive levels. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SymplecticSum ClassicalFPP.SectionFive
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ClassicalFPP.SectionSix.PositivePlane

variable {a b : ℕ} (α : SectionSix.Weight a) (β : SectionSix.Weight b) (ε δ : ℕ) (t : ℝ)
local notation "α₁" => raised α ε
local notation "β₁" => raised β δ
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "C₁" => Rows.labels (α₁) (β₁)
local notation "u₁" => offset ε δ t
local notation "r₁" => correction ε δ t
local notation "Ix" => Fin a ⊕ Fin b

variable {x : ℝ}

theorem row_lower (hx : 0 < x) :
    lower (rowContent α β ε δ t) x = lower (Rows.atRow (α₁) (β₁)) (x+(u₁)) := by
  unfold lower
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact lt_iff α β ε δ t hx (.inl i)

theorem row_equal (hx : 0 < x) :
    equal (rowContent α β ε δ t) x = equal (Rows.atRow (α₁) (β₁)) (x+(u₁)) := by
  unfold equal
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact eq_iff α β ε δ t hx (.inl i)

theorem offset_swap : offset δ ε t = offset ε δ t := by unfold offset; ring

theorem centre_count (hx : 0 < x) :
    Rows.centre (α₁) (β₁) (x+(u₁)) + (r₁) =
      x - ((2 : ℝ) * lower (C₀) x + equal (C₀) x - 1 + ε + δ) / 2 := by
  rw [lower_sum,equal_sum]
  change _ = x - (2 * ((lower (rowContent α β ε δ t) x +
    lower (rowContent β α δ ε t) x : ℕ) : ℝ) +
    ((equal (rowContent α β ε δ t) x + equal (rowContent β α δ ε t) x : ℕ) : ℝ)
    - 1 + ε + δ) / 2
  rw [row_lower α β ε δ t hx,row_lower β α δ ε t hx,
    row_equal α β ε δ t hx,row_equal β α δ ε t hx,offset_swap ε δ t,Rows.centre]
  push_cast
  unfold offset correction
  ring

def levelWeight (i : Ix) : ℂ := Rows.compactWeight (α₁) (β₁) i + ((r₁) : ℂ)

theorem levelWeight_left (i : Fin a) (hi : rowContent α β ε δ t i = x) (hx : 0 < x) :
    levelWeight α β ε δ t (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ) -
      ((δ : ℂ) + 2 * lower (rowContent β α δ ε t) x + equal (rowContent β α δ ε t) x) := by
  have h : Rows.atRow (α₁) (β₁) i = x+(u₁) := (eq_iff α β ε δ t hx (.inl i)).mp hi
  rw [levelWeight,Rows.compactWeight,Sum.elim_inl,Rows.shifted,h,
    row_lower β α δ ε t hx,row_equal β α δ ε t hx,offset_swap ε δ t]
  unfold correction raised
  push_cast
  ring

theorem levelWeight_right (i : Fin b) (hi : rowContent β α δ ε t i = x) (hx : 0 < x) :
    levelWeight α β ε δ t (.inr i) = (((β i : ℝ) + t : ℝ) : ℂ) -
      ((ε : ℂ) + 2 * lower (rowContent α β ε δ t) x + equal (rowContent α β ε δ t) x) := by
  rw [← levelWeight_left β α δ ε t i hi hx]
  have he : correction ε δ t = correction δ ε t := by unfold correction; ring
  rw [levelWeight,levelWeight,he]
  rfl

end ClassicalFPP.SectionSix.PositivePlane
