import ClassicalFPP.SphericalActiveSums
import ClassicalFPP.SphericalActiveParabolic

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


/-- The two active indices form a full interval of the coarser ordering. -/
theorem slot_interval (i : Fin n) (a b : T ⊕ T) (j : J)
    (h : permissible i (slot i a).1 j.1)
    (k : permissible i j.1 (slot i b).1) : j ∈ Set.range (slot i) := by
  have hstep : i.succ.val = i.castSucc.val + 1 := rfl
  rcases j with ⟨j,t⟩
  have he : j = i.castSucc ∨ j = i.succ := by
    cases a <;> cases b <;>
      simp only [permissible,slot_left,slot_right] at h k <;> omega
  rcases he with rfl|rfl
  · exact ⟨.inl t,rfl⟩
  · exact ⟨.inr t,rfl⟩

theorem adjacent_mul (i : Fin n) {X Y : Full} (h : X ∈ adjacent T i)
    (k : Y ∈ adjacent T i) :
    compress i (X * Y) = compress i X * compress i Y := by
  apply compress_mul_of_support
  intro a b j hj
  by_cases e : permissible i (slot i a).1 j.1
  · rw [k j (slot i b) (fun he ↦ hj (slot_interval i a b j e he)),mul_zero]
  · rw [h (slot i a) j e,zero_mul]

/-- The projection of the coarser parabolic onto its active Levi summand. -/
def leviProjection (i : Fin n) : adjacent T i →ₗ⁅ℂ⁆ (PairMat) where
  toLinearMap := (compress i).comp (adjacent T i).incl.toLinearMap
  map_lie' {X Y} := by
    change compress i (X.val * Y.val - Y.val * X.val) =
      compress i X.val * compress i Y.val - compress i Y.val * compress i X.val
    rw [map_sub,adjacent_mul i X.property Y.property,adjacent_mul i Y.property X.property]

theorem Supported.adjacent_mem {i : Fin n} {X : Full} (h : Supported i X) :
    X ∈ adjacent T i := by
  intro a b hab
  by_contra hn
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := h a b hn
  apply hab
  cases u <;> cases v
  · exact .inl le_rfl
  · exact .inl Fin.castSucc_lt_succ.le
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl le_rfl
end ClassicalFPP.SectionNine.ActiveBlock
