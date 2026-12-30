import ClassicalFPP.SectionSevenRowCoroot
import ClassicalFPP.SectionSevenHalfRow
import Mathlib.LinearAlgebra.Basis.SMul

/-! Orientations of the two compact orthogonal rows. Only the
last coordinate of a row of type D can change sign. The positive
coroots are unchanged as a set, even in ranks zero and one. -/

noncomputable section
open Module ClassicalFPP.SectionSeven
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace ClassicalFPP.SectionSix

structure RowSigns (n ε : ℕ) where
  flip : Fin n → Bool
  terminal : ∀ i, flip i = true → ε = 0 ∧ i.val + 1 = n

namespace RowSigns

variable {n ε : ℕ} (s : RowSigns n ε)

def unit (i : Fin n) : ℂˣ := if s.flip i then -1 else 1

def along (ε : ℕ) (x : Fin n → ℂ) : RowSigns n ε where
  flip i := decide (ε = 0 ∧ i.val + 1 = n ∧ (x i).re < 0)
  terminal i h := by
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1⟩

theorem inverse_apply (i : Fin n) (z : ℂ) :
    (s.unit i)⁻¹ • z = if s.flip i then -z else z := by
  cases h : s.flip i <;> simp [unit,h,Units.smul_def]

theorem oriented (ε : ℕ) (x : Fin n → ℂ) :
    Oriented ε (fun i ↦ ((along ε x).unit i)⁻¹ • x i) := by
  intro h i hi
  dsimp only
  rw [inverse_apply]
  by_cases hx : (x i).re < 0
  · simp [along,h,hi,hx,hx.le]
  simp [along,h,hi,hx,le_of_not_gt hx]

theorem row_bounds (x : Fin n → ℂ)
    (hd : ∀ i j : Fin n, i < j → |(x j).re| ≤ (x i).re)
    (ho : ε = 1 → ∀ i, 0 ≤ (x i).re) :
    let y := fun i ↦ (s.unit i)⁻¹ • x i
    (∀ i j : Fin n, i < j → |(y j).re| ≤ (y i).re) ∧
    (ε = 1 → ∀ i, 0 ≤ (y i).re) := by
  dsimp only
  constructor
  · intro i j hij
    have hi : s.flip i ≠ true := fun h ↦ by have := (s.terminal i h).2; omega
    rw [inverse_apply, inverse_apply, if_neg hi]
    cases h : s.flip j <;> simpa using hd i j hij
  intro h i
  have hi : s.flip i ≠ true := fun hf ↦ by have := (s.terminal i hf).1; omega
  rw [inverse_apply, if_neg hi]
  exact ho h i

/-- The permutation of the two weight vectors of each reoriented plane. -/
def axis : CompactRowIndex (Fin ε) (Fin n) → CompactRowIndex (Fin ε) (Fin n)
  | .inl z => .inl z
  | .inr (.inl i) => if s.flip i then .inr (.inr i) else .inr (.inl i)
  | .inr (.inr i) => if s.flip i then .inr (.inl i) else .inr (.inr i)

theorem involutive : Function.Involutive s.axis := by
  rintro (z | i | i)
  · rfl
  · cases h : s.flip i <;> simp [axis,h]
  cases h : s.flip i <;> simp [axis,h]

theorem weight (x : Fin n → ℂ) (i : CompactRowIndex (Fin ε) (Fin n)) :
    compactRowCartanWeight x (s.axis i) =
      compactRowCartanWeight (fun j ↦ s.unit j • x j) i := by
  rcases i with z | i | i
  · rfl
  · cases h : s.flip i <;> simp [axis,compactRowCartanWeight,h,unit,Units.smul_def]
  cases h : s.flip i <;> simp [axis,compactRowCartanWeight,h,unit,Units.smul_def]

variable {I H : Type} [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  (e : Basis I ℂ (Dual ℂ H)) (r : Fin n → I) (u : I → ℂˣ)

private theorem smul_entry (i j : I) (x : ℂ) :
    u j • (if i = j then x else 0) = if i = j then u i • x else 0 := by
  by_cases h : i = j <;> simp [h]

theorem positive_coroot (hu : ∀ i, u (r i) = s.unit i) (Y : H)
    (h : RowCoroot e r ε Y) : RowCoroot (e.unitsSMul u) r ε Y := by
  have hv (j) : (e.unitsSMul u) j Y = u j • (e j Y) := by
    rw [Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, LinearMap.smul_apply]
  rcases h with ⟨h,i,hi⟩ | ⟨i,k,hik,h⟩
  · have hs : s.flip i ≠ true := fun hh ↦ by have := (s.terminal i hh).1; omega
    exact .inl ⟨h,i,fun j ↦ by rw [hv,hi,smul_entry,hu,unit,if_neg hs,one_smul]⟩
  have hi : s.flip i ≠ true := fun hh ↦ by have := (s.terminal i hh).2; omega
  refine .inr ⟨i,k,hik,?_⟩
  rcases h with h|h <;> cases hk : s.flip k
  · left
    intro j
    rw [hv,h,smul_sub,smul_entry,smul_entry,hu,hu]
    simp [unit,hi,hk]
  · right
    intro j
    rw [hv,h,smul_sub,smul_entry,smul_entry,hu,hu]
    split_ifs <;> simp [unit,hi,hk,Units.smul_def]
  · right
    intro j
    rw [hv,h,smul_add,smul_entry,smul_entry,hu,hu]
    simp [unit,hi,hk]
  · left
    intro j
    rw [hv,h,smul_add,smul_entry,smul_entry,hu,hu]
    split_ifs <;> simp [unit,hi,hk,Units.smul_def,sub_eq_add_neg]

end RowSigns
end ClassicalFPP.SectionSix
