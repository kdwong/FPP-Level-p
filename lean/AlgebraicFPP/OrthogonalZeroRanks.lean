import ClassicalFPP.SectionSixSecondMultiplicity

/-! The dimensions of the zero eigenspaces in the two even rows. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 2700

namespace ClassicalFPP.SectionSix

private def indicatorZero (x : ℝ) : ℕ := if x = 0 then 1 else 0

private theorem card_zero_tail {n u : ℕ} (f : Fin n → ℝ) (hu : u ≤ n)
    (ht : ∀ i, f i = 0 → i ∈ Set.range (tailIndex hu)) :
    Fintype.card {i // f i = 0} = ∑ j, indicatorZero (f (tailIndex hu j)) := by
  let g : {j // f (tailIndex hu j) = 0} → {i // f i = 0} :=
    fun j ↦ ⟨tailIndex hu j.val,j.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j he
      have h := congrArg (fun u ↦ u.val.val) he
      change n - u + i.val.val = n - u + j.val.val at h
      exact Subtype.ext (Fin.ext (Nat.add_left_cancel h))
    rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := ht i hi
    exact ⟨⟨j,hi⟩,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g hg)]
  simp [indicatorZero,Fintype.card_subtype,Finset.sum_boole]

variable {a b : ℕ} {α : Weight a} {β : Weight b}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + 0 ≤ 2 * zeroLength α + 0)

local notation "u" => zeroLength α
local notation "r" => retainedRank β (u) 0 0
local notation "f" => rowContent α β 0 0 0
local notation "g" => rowContent β α 0 0 0

include hα hβ hdim in
theorem zero_forces_tail_left (i : Fin a) (hi : (f) i = 0) :
    i ∈ Set.range (tailIndex (SectionFive.zeroLength_le α)) := by
  obtain ⟨((j|j)|z),he⟩ := retained_of_zero hα hβ hdim (.inl (.inl i)) hi
  · exact ⟨j,Sum.inl.inj (Sum.inl.inj he)⟩
  · simp [tailCoordinates] at he
  simp [tailCoordinates] at he

include hα hβ hdim in
theorem zero_forces_tail_right (i : Fin b) (hi : (g) i = 0) :
    i ∈ Set.range (tailIndex (retained_le β (u) 0 0)) := by
  obtain ⟨((j|j)|z),he⟩ := retained_of_zero hα hβ hdim (.inl (.inr i)) hi
  · simp [tailCoordinates] at he
  · exact ⟨j,Sum.inr.inj (Sum.inl.inj he)⟩
  simp [tailCoordinates] at he

include hα hβ hdim in
theorem zero_implies_weight_zero (i : Fin a) (hi : (f) i = 0) : α i = 0 := by
  obtain ⟨j,rfl⟩ := zero_forces_tail_left hα hβ hdim i hi
  exact (SectionFive.zero_iff_tail hα _).mpr (Nat.le_add_right _ _)

include hα hβ hdim in
/-- If the even compact remainder is nontrivial, its last coordinate
has content zero. All other zero contents of the smaller row have a
matching coordinate in the larger row. -/
theorem zero_ranks (hd : 2 * (r) + 0 < 2 * (u) + 0) :
    Fintype.card {i // (g) i = 0} < Fintype.card {i // (f) i = 0} := by
  rw [card_zero_tail (g) _ (zero_forces_tail_right hα hβ hdim),
    card_zero_tail (f) _ (zero_forces_tail_left hα hβ hdim)]
  have h₁ := sum_large_contents hα hβ (by decide : 0 ≤ 1) (by decide : 0 ≤ 1) hdim indicatorZero
  have h₂ := sum_small_contents (δ := 0) hα hβ (by decide : 0 ≤ 1) indicatorZero
  have h₃ := sum_tail_contents hβ (retained_le β (u) 0 0) (retainedRank_bounds hβ hdim).1
    rfl indicatorZero
  have hfix : 0 < ∑ j : Fin ((u) - (r)), indicatorZero (fixedCoordinate 0 j.val) := by
    apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    exact ⟨⟨0,by omega⟩,Finset.mem_univ _,by simp [indicatorZero,fixedCoordinate]⟩
  simp only [Nat.sub_zero,zero_add,add_zero,smallRow] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  omega

end ClassicalFPP.SectionSix
