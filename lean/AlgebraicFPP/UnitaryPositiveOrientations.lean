import AlgebraicFPP.UnitaryOrientedCompactRows
import AlgebraicFPP.Symplectic.UnitaryTemperedPacket

/-! Independent changes of orientation for parallelograms with positive exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

/-- The parallelograms on which the two choices of orientation
belong to the same constituent. -/
abbrev PositiveParallelogram :=
  {k : Fin d.length // (d.block k).IsParallelogram ∧
    ∀ i, 0 < (d.block k).exponent i}

def extendPositive (u : d.PositiveParallelogram → Bool) (k : Fin d.length) : Bool :=
  if h : (d.block k).IsParallelogram ∧ ∀ i, 0 < (d.block k).exponent i then
    u ⟨k,h⟩ else false

theorem extendPositive_apply (u : d.PositiveParallelogram → Bool) (k : d.PositiveParallelogram) :
    d.extendPositive u k.val = u k := by
  rw [extendPositive,dif_pos k.property]

theorem extendPositive_wall (u : d.PositiveParallelogram → Bool) (k : d.Wall) :
    d.extendPositive u k.val = false := by
  obtain ⟨i,h⟩ := k.property.2
  rw [extendPositive,dif_neg (fun hp ↦ (hp.2 i).ne' h)]

theorem orient_eq_on_parallelograms {s t : Fin d.length → Bool}
    (h : ∀ k, (d.block k).IsParallelogram → s k = t k) :
    d.orient s = d.orient t := by
  unfold orient
  congr 1
  funext k
  by_cases hk : (d.block k).IsParallelogram
  · rw [h k hk]
  cases e : (d.block k).shape <;>
    simp [UnitaryBlock.IsParallelogram,UnitaryBlock.reversed,e] at hk ⊢

theorem orient_restrict_positive (hd : d.IsValid)
    (s : Fin d.length → Bool) (hs : ∀ k : d.Wall, s k.val = false) :
    d.orient s = d.orient (d.extendPositive (fun k ↦ s k.val)) := by
  apply d.orient_eq_on_parallelograms
  intro k hk
  unfold extendPositive
  split
  · rfl
  next hn =>
    have he : ∃ i, (d.block k).exponent i = 0 := by
      by_contra hy
      exact hn ⟨hk,fun i ↦ ((hd.1 k).2.2.2 i).lt_of_ne fun h ↦ hy ⟨i,h.symm⟩⟩
    exact hs ⟨k,hk,he⟩

theorem top_from_parallelogram (hd : d.IsValid) (k : Fin d.length)
    (hk : (d.block k).IsParallelogram) :
    ∃ i, d.topBlock i = k := by
  have eq : (d.block k).topSize = (d.block k).bottomSize := by
    have hs := (hd.1 k).2.1
    rcases hk with h|h <;> rw [h] at hs <;> exact hs
  have hp : 0 < (d.block k).topSize := by
    have h := (hd.1 k).1
    omega
  rw [← hd.2.2.1 k] at hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

end UnitaryBlockDatum

end ClassicalFPP
