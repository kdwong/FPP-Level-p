import ClassicalFPP.SphericalActiveTotalProjection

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


/-- Remove the boundary between the two adjacent summands. Keeping a zero
in the second position lets both families have the same index set. -/
def mergedAxes (T : Type) [DecidableEq T] (i : Fin n) (j : I) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  if j = i.castSucc then pairAxis T i else if j = i.succ then 0 else axis T j

theorem mergedAxes_fixed (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) :
    (∀ j, e (mergedAxes T i j) = mergedAxes T i j) ↔
    e (pairAxis T i) = pairAxis T i ∧
      ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j := by
  constructor
  · intro h
    refine ⟨by simpa [mergedAxes] using h i.castSucc, ?_⟩
    intro j hj hj'
    simpa [mergedAxes,hj,hj'] using h j
  rintro ⟨hp,ha⟩ j
  unfold mergedAxes
  split
  · exact hp
  next h =>
    split
    · exact map_zero _
    next h' => exact ha j h h'

theorem mergedAxes_of_axes (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : ∀ j, e (axis T j) = axis T j) : ∀ j, e (mergedAxes T i j) = mergedAxes T i j :=
  (mergedAxes_fixed i e).mpr ⟨by rw [pairAxis,map_add,h,h], fun j _ _ ↦ h j⟩

theorem direction_fixed (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : ∀ j, e (axis T j) = axis T j) : e (direction T i) = direction T i := by
  rw [direction,map_sub,h,h]

theorem Supported.pair_commute {i : Fin n} {X : Full} (h : Supported i X) :
    ⁅X,pairAxis T i⁆ = 0 := by
  ext a b
  rw [← lie_skew, pairAxis,add_lie,Matrix.neg_apply,Matrix.add_apply,
    axis_bracket,axis_bracket,Matrix.zero_apply]
  by_cases hz : X a b = 0
  · simp [hz]
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h a b hz
  rw [← hu,← hv]
  cases u <;> cases v <;> simp [slot_left,slot_right,Fin.castSucc_lt_succ.ne,
    Fin.castSucc_lt_succ.ne.symm]

theorem Supported.spectator_commute {i : Fin n} {X : Full} (h : Supported i X)
    (j : I) (hj : j ≠ i.castSucc) (hk : j ≠ i.succ) :
    ⁅X,axis T j⁆ = 0 := by
  ext a b
  rw [← lie_skew,Matrix.neg_apply,axis_bracket,Matrix.zero_apply]
  by_cases hz : X a b = 0
  · simp [hz]
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h a b hz
  rw [← hu,← hv]
  cases u <;> cases v <;> simp [slot_left,slot_right,hj.symm,hk.symm]

/-- Every matrix supported on the active plane lies in the common
centralizer of the merged projections. -/
theorem Supported.mergedAxes_commute {i : Fin n} {X : Full} (h : Supported i X) (j : I) :
    ⁅X,mergedAxes T i j⁆ = 0 := by
  unfold mergedAxes
  split
  · exact h.pair_commute
  next hj =>
    split
    · exact lie_zero _
    next hk => exact h.spectator_commute j hj hk

end ClassicalFPP.SectionNine.ActiveBlock
