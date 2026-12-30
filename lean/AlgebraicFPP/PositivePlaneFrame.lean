import AlgebraicFPP.PositivePlaneCounts

/-! The two colour classes of a positive compact fibre and their matching. -/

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

open PolarRestriction

variable {n : ℕ} {x : ℝ}
  (hα : Antitone α) (hβ : Antitone β)
  (hx : 0 < x)
local notation "W" => levelWeight α β ε δ t

include hα hβ hx in
theorem same_side (i k : Ix) (hi : (C₀) i = x) (hk : (C₀) k = x)
    (hs : Rows.side i = Rows.side k) : (W) i = (W) k := by
  unfold levelWeight
  exact congrArg (· + ((r₁) : ℂ)) (Rows.weight_same (raised_anti α ε hα)
    (raised_anti β δ hβ) (((eq_iff α β ε δ t hx i).mp hi).trans
      ((eq_iff α β ε δ t hx k).mp hk).symm) hs)

include hα hβ hx in
theorem matching (f : Fin n ≃ {i // (C₀) i = x}) :
    ∃ (R : Frame (fun i ↦ Rows.side (f i).val)) (b₀ : Bool),
    (b₀ = true → ∀ i, R.mate i ≠ i) ∧ ∀ i,
      (W) (f i).val + (W) (f (R.permutation b₀ i)).val =
        2 * (↑(Rows.centre (α₁) (β₁) (x+(u₁)) + (r₁)) : ℂ) := by
  let j : {i // (C₀) i = x} ≃ {i // (C₁) i = x+(u₁)} :=
    { toFun := fun i ↦ ⟨i.val,(eq_iff α β ε δ t hx i.val).mp i.property⟩
      invFun := fun i ↦ ⟨i.val,(eq_iff α β ε δ t hx i.val).mpr i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨R,b₀,hb,h⟩ := Rows.choose (f.trans j) (raised_anti α ε hα) (raised_anti β δ hβ)
  refine ⟨R,b₀,hb,fun i ↦ ?_⟩
  have he : Rows.compactWeight (α₁) (β₁) (f i).val +
      Rows.compactWeight (α₁) (β₁) (f (R.permutation b₀ i)).val =
        2 * (Rows.centre (α₁) (β₁) (x+(u₁)) : ℂ) := h i
  rw [levelWeight,levelWeight,Complex.ofReal_add,add_add_add_comm]
  exact (congrArg (fun y : ℂ ↦ y + ((r₁ : ℂ) + (r₁ : ℂ))) he).trans (by ring)

end ClassicalFPP.SectionSix.PositivePlane
