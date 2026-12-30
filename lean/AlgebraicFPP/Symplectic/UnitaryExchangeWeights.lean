import ClassicalFPP.SectionThreeUnitaryLocal
import Mathlib.Analysis.Convex.Hull

/-! Compact branching on two paired axes of a unitary interval. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)


/-- Pair the two diagonal entries with the sum of the diagonal and
off-diagonal Casimir terms for the positive root of U(2). -/
def exchangeCasimir (u v : ℝ) : ℝ := u * (u + 1) + v * (v - 1)

def exchangeIncrement (c γ : ℝ) (j : ℕ) : ℝ :=
  (exchangeCasimir (2*c + j) (2*γ - j) - exchangeCasimir (2*c) (2*γ)) / 4

/-- In the restriction of the tensor product with the defining and dual
defining modules, each coordinate of a weight before tensoring belongs
to the convex hull of the entries of the highest weight. On the selected
pair the defining module adds zero or one and the dual subtracts zero or
one. The integer j is the increase in the first angular entry. -/
def PairWeight (a b : Fin d.length) (r : Bool) (j : ℕ) : Prop :=
  ∃ u ∈ convexHull ℝ (d.entry r '' Set.Icc a b),
  ∃ v ∈ convexHull ℝ (d.entry (!r) '' Set.Icc a b),
  ∃ e f : Bool, u + (if e then 1 else 0) + (v - (if f then 1 else 0)) =
    2 * (d.block a).content - j

variable {d} {a b : Fin d.length} {r : Bool}

/-- Only the initial summand and its first neighbour can occur. -/
theorem pairWeight_bound (hd : d.IsValid) (flat : d.Flat a b r)
    {j : ℕ} (h : d.PairWeight a b r j) :
    j ≤ 1 ∧ ∃ u v : ℝ, d.entry r a ≤ u ∧ d.entry (!r) a - 1 ≤ v ∧
      u + v = 2 * (d.block a).content - j := by
  obtain ⟨u,hu,v,hv,e,f,eq⟩ := h
  have hu' : d.entry r a ≤ u := by
    refine (convexHull_min (t := Set.Ici (d.entry r a)) ?_ (convex_Ici _) hu)
    rintro _ ⟨k,⟨ak,kb⟩,rfl⟩
    exact (flat k ak kb).symm.le
  have hv' : d.entry (!r) a ≤ v := by
    refine (convexHull_min (t := Set.Ici (d.entry (!r) a)) ?_ (convex_Ici _) hv)
    rintro _ ⟨k,⟨ak,kb⟩,rfl⟩
    change d.entry (!r) a ≤ d.entry (!r) k
    have le : (d.block a).content ≤ (d.block k).content := hd.2.1.monotone ak
    linarith [d.entry_sum r k, d.entry_sum r a, flat k ak kb]
  have U : d.entry r a ≤ u + (if e then 1 else 0) := by
    split <;> linarith
  have V : d.entry (!r) a - 1 ≤ v - (if f then 1 else 0) := by
    split <;> linarith
  refine ⟨?_,_,_,U,V,eq⟩
  have le : (j : ℝ) ≤ 1 := by linarith [d.entry_sum r a]
  exact_mod_cast le

theorem exchangeIncrement_regular (hd : d.IsValid) (flat : d.Flat a b r)
    {j : ℕ} (h : d.PairWeight a b r j) (hj : 0 < j)
    {c s : ℝ} (tests : d.Exchange a r c s) :
    Regular (exchangeIncrement c (d.block a).content j) s := by
  obtain ⟨le,u,v,hu,hv,hj'⟩ := pairWeight_bound hd flat h
  have eq : j = 1 := by omega
  subst j
  have hc : exchangeIncrement c (d.block a).content 1 =
      c - (d.block a).content + (1 : ℕ) := by
    unfold exchangeIncrement exchangeCasimir
    push_cast
    ring
  rw [hc]
  exact tests 1 u v hu hv hj' 1 le_rfl le_rfl

end ClassicalFPP.UnitaryBlockDatum
