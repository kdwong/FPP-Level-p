import SharedGK.Modules.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith
/-! The compact axes, the two rows and the joint infinitesimal character. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFive

/-- A pair (c,x) accounts for one axis in each row. Unpaired axes of
the same content cannot remain in both rows. -/
structure CartanData where
  upper : Multiset ℝ
  lower : Multiset ℝ
  pairs : Multiset (ℝ × ℝ)
  disjoint : ∀ y ∈ upper, y ∉ lower
  dominant : ∀ z ∈ pairs, 0 ≤ z.2

namespace CartanData
variable (f : CartanData)

def top := f.upper + f.pairs.map Prod.fst
def bottom := f.lower + f.pairs.map Prod.fst
def cartan := (f.upper + f.lower).map (fun y ↦ (y, (0 : ℝ))) + f.pairs +
  f.pairs.map (fun z ↦ (z.1, -z.2))

def Rows {p q : ℕ} (c : Fin p ⊕ Fin q → ℝ) : Prop :=
  f.top = Finset.univ.val.map (c ∘ Sum.inl) ∧ f.bottom = Finset.univ.val.map (c ∘ Sum.inr)

def Spectrum {ι : Type} [Fintype ι] (c v : ι → ℝ) : Prop :=
  f.cartan = Finset.univ.val.map (fun i ↦ (c i, v i - c i))

def Window (ℓ h : ℝ) : Prop :=
  0 ≤ ℓ ∧ ℓ + 1 < h ∧ ∀ z ∈ f.cartan, |z.1 + z.2| ≤ ℓ ∨ h ≤ |z.1 + z.2|

/-- The two boundary estimates, under the sole condition on small centres. -/
def Boundary (ℓ h : ℝ) : Prop :=
  (∀ z ∈ f.pairs, z.1 ≤ 1 → z.1 ≤ ℓ) → ∀ z ∈ f.pairs,
    (1 < z.1 → z.1 < h → z.1 + z.2 ≤ ℓ) ∧ (h ≤ z.1 → h ≤ z.1 - z.2)

def SmallCrossing (h : ℝ) := ∃ z ∈ f.pairs, z.1 ≤ 1 ∧ h ≤ z.1 + z.2

/-- An initial set of contents includes all repeated occurrences. -/
def restrict (S : Set ℝ) : CartanData where
  upper := f.upper.filter (· ∈ S)
  lower := f.lower.filter (· ∈ S)
  pairs := f.pairs.filter (·.1 ∈ S)
  disjoint _ hx hy := f.disjoint _ (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hy).1
  dominant _ hx := f.dominant _ (Multiset.mem_filter.mp hx).1

def orient (swap : Bool) : CartanData :=
  if swap then ⟨f.lower, f.upper, f.pairs, fun y hy hx ↦ f.disjoint y hx hy, f.dominant⟩ else f

end CartanData

/-- Ordered compact axes of a symplectic direct factor. -/
def RowAxes {p q r t : ℕ} (swap : Bool) (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q) : Prop :=
  if swap then ∃ (a : Fin r → Fin q) (b : Fin t → Fin p),
    StrictMono a ∧ StrictMono b ∧ e = Sum.elim (Sum.inr ∘ a) (Sum.inl ∘ b)
  else ∃ (a : Fin r → Fin p) (b : Fin t → Fin q),
    StrictMono a ∧ StrictMono b ∧ e = Sum.map a b

/-- A surjective ordered choice of axes without exchanging the two
compact factors preserves the lengths of both rows. -/
theorem RowAxes.full {p q r t : ℕ} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
    (he : RowAxes false e) (hs : Function.Surjective e) : r = p ∧ t = q := by
  simp only [RowAxes, Bool.false_eq_true, ↓reduceIte] at he
  obtain ⟨a, b, ha, hb, rfl⟩ := he
  have sa : Function.Surjective a := by
    intro i
    obtain ⟨j, h⟩ := hs (.inl i)
    cases j with
    | inl j => exact ⟨j, Sum.inl.inj h⟩
    | inr j => cases h
  have sb : Function.Surjective b := by
    intro i
    obtain ⟨j, h⟩ := hs (.inr i)
    cases j with
    | inl j => cases h
    | inr j => exact ⟨j, Sum.inr.inj h⟩
  constructor
  · simpa using Fintype.card_congr (Equiv.ofBijective a ⟨ha.injective, sa⟩)
  · simpa using Fintype.card_congr (Equiv.ofBijective b ⟨hb.injective, sb⟩)

theorem RowAxes.eq_id {p q : ℕ} {e : Fin p ⊕ Fin q → Fin p ⊕ Fin q}
    (he : RowAxes false e) : e = id := by
  simp only [RowAxes, Bool.false_eq_true, ↓reduceIte] at he
  obtain ⟨a, b, ha, hb, rfl⟩ := he
  rw [ha.eq_id, hb.eq_id]
  funext i
  cases i <;> rfl

namespace CartanData

theorem eq_of_components {f g : CartanData} (hu : f.upper = g.upper)
    (hl : f.lower = g.lower) (hp : f.pairs = g.pairs) : f = g := by
  cases f
  cases g
  cases hu
  cases hl
  cases hp
  rfl

/-- Restriction to a set containing both rows fixes all the line
parameters, with their multiplicities. -/
theorem restrict_eq_of_rows {p q : ℕ} {f : CartanData} {c : Fin p ⊕ Fin q → ℝ}
    (rows : f.Rows c) {S : Set ℝ} (hS : ∀ i, c i ∈ S) : f.restrict S = f := by
  have topmem (x : ℝ) (hx : x ∈ f.top) : x ∈ S := by
    rw [rows.1] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hS (.inl i)
  have botmem (x : ℝ) (hx : x ∈ f.bottom) : x ∈ S := by
    rw [rows.2] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hS (.inr i)
  apply eq_of_components
  · exact Multiset.filter_eq_self.mpr fun x hx ↦ topmem x (Multiset.mem_add.mpr (.inl hx))
  · exact Multiset.filter_eq_self.mpr fun x hx ↦ botmem x (Multiset.mem_add.mpr (.inl hx))
  · exact Multiset.filter_eq_self.mpr fun z hz ↦
      topmem z.1 (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem Prod.fst hz)))

private theorem unmatched {f g : CartanData} (ht : f.top = g.top) (hb : f.bottom = g.bottom) :
    f.upper = g.upper ∧ f.lower = g.lower := by
  have hmin (d : CartanData) (x : ℝ) :
      (d.pairs.map Prod.fst).count x = min (d.top.count x) (d.bottom.count x) := by
    simp only [top, bottom, Multiset.count_add]
    by_cases h : x ∈ d.upper
    · rw [Multiset.count_eq_zero.mpr (d.disjoint x h), zero_add, min_eq_right (Nat.le_add_left _ _)]
    · rw [Multiset.count_eq_zero.mpr h, zero_add, min_eq_left (Nat.le_add_left _ _)]
  have e : f.pairs.map Prod.fst = g.pairs.map Prod.fst := by
    apply Multiset.ext.mpr
    intro x
    rw [hmin, hmin, ht, hb]
  unfold top at ht
  unfold bottom at hb
  rw [e] at ht hb
  exact ⟨add_right_cancel ht, add_right_cancel hb⟩

/-- The two compact rows and the joint Cartan multiset determine every
unpaired entry and every pair, including the pairs of exponent zero. -/
theorem eq_of_cartan {f g : CartanData} (ht : f.top = g.top) (hb : f.bottom = g.bottom)
    (hc : f.cartan = g.cartan) : f = g := by
  obtain ⟨hu, hl⟩ := unmatched ht hb
  apply eq_of_components hu hl
  let inv : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, -z.2)
  let norm : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, |z.2|)
  have he : f.pairs + f.pairs.map inv = g.pairs + g.pairs.map inv := by
    unfold cartan at hc
    rw [hu, hl, add_assoc, add_assoc] at hc
    exact add_left_cancel hc
  have image (d : CartanData) :
      (d.pairs + d.pairs.map inv).map norm = d.pairs + d.pairs := by
    rw [Multiset.map_add, Multiset.map_map]
    have hnorm : d.pairs.map norm = d.pairs := by
      calc
        d.pairs.map norm = d.pairs.map id := by
          apply Multiset.map_congr rfl
          intro z hz
          exact Prod.ext rfl (abs_of_nonneg (d.dominant z hz))
        _ = d.pairs := Multiset.map_id _
    have comp : norm ∘ inv = norm := by funext z; simp [norm, inv]
    rw [comp, hnorm]
  have hsum : f.pairs + f.pairs = g.pairs + g.pairs := by
    rw [← image f, he, image g]
  apply Multiset.ext.mpr
  intro z
  have hc' := congrArg (Multiset.count z) hsum
  simp only [Multiset.count_add] at hc'
  omega

theorem eq_of_spectrum {p q : ℕ} {c v : Fin p ⊕ Fin q → ℝ}
    {f g : CartanData} (hf : f.Rows c) (hg : g.Rows c)
    (sf : f.Spectrum c v) (sg : g.Spectrum c v) : f = g :=
  eq_of_cartan (hf.1.trans hg.1.symm) (hf.2.trans hg.2.symm)
    ((show f.cartan = _ from sf).trans (show g.cartan = _ from sg).symm)

end CartanData
end ClassicalFPP.SectionFive
