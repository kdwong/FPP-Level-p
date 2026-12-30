import ClassicalFPP.SphericalActiveColumns

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


theorem sum_slot (i : Fin n) (f : (J) → ℂ)
    (h : ∀ j, j ∉ Set.range (slot i) → f j = 0) :
    ∑ j, f j = ∑ a, f (slot i a) := by
  rw [← Finset.sum_image (slot_injective i).injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact h j (by simpa using hj)

/-- A matrix vanishing off the active rows and columns. -/
def Supported (i : Fin n) (X : Full) : Prop :=
  ∀ a b, X a b ≠ 0 → a ∈ Set.range (slot i) ∧ b ∈ Set.range (slot i)

theorem compress_mul_of_support (i : Fin n) (X Y : Full)
    (h : ∀ a b j, j ∉ Set.range (slot i) → X (slot i a) j * Y j (slot i b) = 0) :
    compress i (X * Y) = compress i X * compress i Y := by
  ext a b
  rw [compress_apply,Matrix.mul_apply,Matrix.mul_apply]
  exact sum_slot i (fun j ↦ X (slot i a) j * Y j (slot i b)) (h a b)

theorem Supported.compress_left {i : Fin n} {X : Full} (h : Supported i X) (Y : Full) :
    compress i (X * Y) = compress i X * compress i Y := by
  apply compress_mul_of_support
  intro a b j hj
  exact mul_eq_zero_of_left (Classical.byContradiction fun hn ↦ hj (h _ _ hn).2) _

theorem Supported.compress_right {i : Fin n} {X : Full} (h : Supported i X) (Y : Full) :
    compress i (Y * X) = compress i Y * compress i X := by
  apply compress_mul_of_support
  intro a b j hj
  exact mul_eq_zero_of_right _ (Classical.byContradiction fun hn ↦ hj (h _ _ hn).1)

theorem Supported.compress_bracket {i : Fin n} {X : Full} (h : Supported i X) (Y : Full) :
    compress i ⁅X,Y⁆ = compress i X * compress i Y - compress i Y * compress i X := by
  change compress i (X*Y - Y*X) = _
  rw [map_sub,h.compress_left,h.compress_right]

theorem Supported.trace_left {i : Fin n} {X : Full} (h : Supported i X) (Y : Full) :
    Matrix.trace (X * Y) = Matrix.trace (compress i X * compress i Y) := by
  rw [← h.compress_left]
  apply sum_slot i (fun j ↦ (X*Y) j j)
  intro j hj
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_left
    (Classical.byContradiction fun hn ↦ hj (h j k hn).1) _

theorem Supported.trace_right {i : Fin n} {X : Full} (h : Supported i X) (Y : Full) :
    Matrix.trace (Y * X) = Matrix.trace (compress i Y * compress i X) := by
  rw [Matrix.trace_mul_comm,h.trace_left,Matrix.trace_mul_comm]
end ClassicalFPP.SectionNine.ActiveBlock
