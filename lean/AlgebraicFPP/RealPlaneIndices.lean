import AlgebraicFPP.AngularOrders

/-! Indexing the real diagonal lists. Every plane of degree at least
two contributes two opposite entries. Each remaining coordinate
contributes one entry, including the unpaired coordinate in odd degree. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionNine.TypeBD

variable {n N : ℕ} {odd : Bool}
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

namespace PlaneIndices
variable {c : ℕ}

def label (hN : N = 2*n + odd.toNat) (hc : c ≤ n) : J → Fin (N-c)
  | .inl k => ⟨2*n - c + k.val,by omega⟩
  | .inr (.inl i) => ⟨i.val,by omega⟩
  | .inr (.inr i) => ⟨if i.val < c then i.val else n + (i.val - c),by split <;> omega⟩

def positive : J → Bool := Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true) (fun _ ↦ false))

def entry (hN : N = 2*n + odd.toNat) (hc : c ≤ n) (b : Bool) (i : Fin (N-c)) : J :=
  if h : i.val < n then
    if b = true ∨ c ≤ i.val then .inr (.inl ⟨i.val,h⟩) else .inr (.inr ⟨i.val,h⟩)
  else if k : i.val < n + (n-c) then .inr (.inr ⟨i.val - n + c,by omega⟩)
  else .inl ⟨i.val - (n + (n-c)),by omega⟩

variable (hN : N = 2*n + odd.toNat) (hc : c ≤ n)

theorem label_entry (b : Bool) (i : Fin (N-c)) :
    label hN hc (entry hN hc b i) = i := by
  apply Fin.ext
  unfold entry
  split_ifs <;> simp only [label] <;> (try split_ifs) <;> omega

theorem cover (j : J) : entry hN hc (positive j) (label hN hc j) = j := by
  rcases j with k|i|i
  · have hj : ¬ 2*n - c + k.val < n := by omega
    have hk : ¬ 2*n - c + k.val < n + (n-c) := by omega
    simp [entry,label,hj,hk,Fin.ext_iff]
    omega
  · simp [entry,label,positive]
  · by_cases h : i.val < c
    · simp [entry,label,h,positive,not_le.mpr h]
    have hj : ¬ n + (i.val - c) < n := by omega
    have hk : n + (i.val - c) < n + (n-c) := by omega
    simp [entry,label,h,hj,hk,Fin.ext_iff]
    omega

theorem shared (i : Fin (N-c)) (hi : c ≤ i.val) (b : Bool) :
    entry hN hc b i = entry hN hc true i := by
  simp [entry,hi]

theorem sign (i : Fin (N-c)) (hi : i.val < c) (b : Bool) :
    positive (entry hN hc b i) = b := by
  have h : i.val < n := by omega
  cases b <;> simp [positive,entry,h,not_le.mpr hi]

end PlaneIndices
end ClassicalFPP.SectionNine.TypeBD
