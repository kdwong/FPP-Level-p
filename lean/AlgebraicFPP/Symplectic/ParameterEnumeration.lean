import SharedGK.Modules.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-! Enumerating a multiset of labelled parameters over a fixed projection. -/
noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP

/-- A repeated first coordinate does not determine its continuous
character. Enumerate the original pairs, preserving both entries. -/
theorem enumerate_parameters {α β : Type} (f : α → β) (u : Finset α) (L : Multiset (β × ℝ))
    (h : L.map Prod.fst = u.val.map f) :
    ∃ g : α → ℝ, L = u.val.map (fun i ↦ (f i, g i)) := by
  induction u using Finset.induction_on generalizing L with
  | empty =>
    have hh := congrArg Multiset.card h
    simp at hh
    exact ⟨fun _ ↦ 0, by simpa using hh⟩
  | @insert i u hi ih =>
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons] at h
    obtain ⟨⟨x,t⟩, hm, he⟩ := Multiset.mem_map.mp
      (show f i ∈ L.map Prod.fst from h.symm ▸ Multiset.mem_cons_self _ _)
    change x = f i at he
    subst x
    obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.map_cons, Multiset.cons_inj_right] at h
    obtain ⟨g, rfl⟩ := ih L' h
    refine ⟨Function.update g i t, ?_⟩
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Function.update_self]
    congr 1
    exact Multiset.map_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (show a ≠ i from fun h ↦ hi (h ▸ Finset.mem_val.mp ha))]

end ClassicalFPP
