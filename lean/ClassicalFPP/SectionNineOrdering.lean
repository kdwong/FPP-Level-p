import ClassicalFPP.SectionNineGap
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.PiLex
import Mathlib.Order.Fin.Basic
import Mathlib.GroupTheory.Perm.Fin

/-! Reversal of equal-velocity blocks followed by exchanges of distinct velocities. -/
noncomputable section
namespace ClassicalFPP.SectionNine

variable {n : ℕ}
local notation "I" => Fin (n+1)

abbrev adjacent (i : Fin n) : Equiv.Perm I := Equiv.swap i.castSucc i.succ

theorem adjacent_involutive (i : Fin n) : Function.Involutive (adjacent i) :=
  fun j ↦ by simp [adjacent]

/-- To establish a property of all orderings, it suffices to establish
it for permutations preserving the given decreasing list and to pass
across adjacent strict descents in the reverse ordering. -/
theorem ordering_induction {α : Type*} [LinearOrder α] (f : I → α) (hf : Antitone f)
    (p : Equiv.Perm I → Prop)
    (hbase : ∀ σ : Equiv.Perm I, f ∘ σ = f → p σ)
    (hstep : ∀ (σ : Equiv.Perm I) (i : Fin n), f (σ i.castSucc) < f (σ i.succ) →
      p ((adjacent i).trans σ) → p σ) (τ : Equiv.Perm I) : p τ := by
  classical
  by_contra ht
  let bad := Finset.univ.filter fun σ ↦ ¬ p σ
  have hn : bad.Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  obtain ⟨σ, hσ, hm⟩ := Finset.exists_max_image bad
    (fun σ ↦ toLex (f ∘ σ)) hn
  have hp := (Finset.mem_filter.mp hσ).2
  have ha : Antitone (f ∘ σ) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    by_contra! hi
    let π := (adjacent i).trans σ
    have hπ : π ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hp (hstep σ i hi h)⟩
    apply (hm π hπ).not_gt
    refine ⟨i.castSucc, ?_, ?_⟩
    · intro j hj
      have hj' : j ≠ i.succ := (hj.trans Fin.castSucc_lt_succ).ne
      change f (σ j) = f (σ (Equiv.swap i.castSucc i.succ j))
      rw [Equiv.swap_apply_of_ne_of_ne hj.ne hj']
    · change f (σ i.castSucc) < f (σ (Equiv.swap i.castSucc i.succ i.castSucc))
      rw [Equiv.swap_apply_left]
      exact hi
  exact hp (hbase σ (Tuple.unique_antitone (τ := Equiv.refl _) ha hf))

/-- Sorting by the original labels leaves only the identity. -/
theorem permutation_induction (p : Equiv.Perm I → Prop) (hbase : p (Equiv.refl _))
    (hstep : ∀ (σ : Equiv.Perm I) (i : Fin n), σ i.succ < σ i.castSucc →
      p ((adjacent i).trans σ) → p σ) : ∀ σ, p σ := by
  apply ordering_induction (fun i : I ↦ OrderDual.toDual i) (fun _ _ h ↦ h) p _ hstep
  intro σ he
  have e : σ = Equiv.refl _ := Equiv.ext fun i ↦ OrderDual.toDual.injective (congrFun he i)
  exact e.symm ▸ hbase

end ClassicalFPP.SectionNine
