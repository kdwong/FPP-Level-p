import ClassicalFPP.SectionFourUnitaryReversalSites
import Mathlib.Data.Fintype.Sum

/-! The actual balanced-block reversal preserves the absolute shifted
sites after unfolding to the original symplectic compact weight. -/

noncomputable section
open scoped Classical

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {p q : ℕ}

theorem foldedUnitaryWeight_top_site (μ : Fin (p + q) → ℤ) (i : Fin p) :
    unitaryTopSite (foldedUnitaryWeight μ) i =
      (site μ (foldedTopIndex q i) : ℝ) := by
  simp only [unitaryTopSite, foldedUnitaryWeight, site, foldedTopIndex,
    Fin.val_castAdd, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Int.cast_mul, Int.cast_ofNat, Nat.cast_add]
  ring

theorem foldedUnitaryWeight_bottom_site (μ : Fin (p + q) → ℤ) (j : Fin q) :
    unitaryBottomSite (foldedUnitaryWeight μ) j =
      -(site μ (foldedBottomIndex p j) : ℝ) := by
  have hr : j.rev.val + j.val + 1 = q := by
    simp only [Fin.val_rev]
    have := j.isLt
    omega
  have hr' : (j.rev.val : ℝ) + j.val + 1 = q := by exact_mod_cast hr
  simp only [unitaryBottomSite, foldedUnitaryWeight, site, foldedBottomIndex,
    Fin.val_natAdd, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Int.cast_mul, Int.cast_ofNat, Nat.cast_add]
  linarith

/-- Decomposition into the initial row and the reverse of the final row. -/
theorem foldedIndex_multiset_map {S : Type*}
    (f : Fin (p + q) → S) :
    Finset.univ.val.map f =
      Finset.univ.val.map (fun i : Fin p ↦ f (foldedTopIndex q i)) +
        Finset.univ.val.map (fun j : Fin q ↦ f (foldedBottomIndex p j)) := by
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) :=
    (Equiv.sumCongr (Equiv.refl (Fin p)) Fin.revPerm).trans finSumFinEquiv
  have he : Finset.univ.val.map f =
      (Finset.univ.val : Multiset (Fin p ⊕ Fin q)).map (f ∘ e) := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [he]
  change (Finset.univ.val.disjSum Finset.univ.val).map (f ∘ e) = _
  rw [Multiset.map_disjSum]
  rfl

/-- Folding identifies the absolute unitary shifted sites with the
original absolute symplectic sites, retaining every multiplicity. -/
theorem foldedUnitaryWeight_absolute_shiftedSites (μ : Fin (p + q) → ℤ) :
    (unitaryShiftedSites (foldedUnitaryWeight μ)).map (fun x : ℝ ↦ |x|) =
      (absoluteSites μ).map (fun k : ℕ ↦ (k : ℝ)) := by
  simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map,
    Function.comp_def, foldedUnitaryWeight_top_site, foldedUnitaryWeight_bottom_site,
    abs_neg]
  have he := foldedIndex_multiset_map (p := p) (q := q)
    (fun i ↦ |(site μ i : ℝ)|)
  rw [← he]
  simp only [absoluteSites, Multiset.map_map, Function.comp_def, Nat.cast_natAbs,
    Int.cast_abs]

/-- The absolute shifted-site multiset of the original symplectic
weight is unchanged by an actual balanced unitary-block reversal. -/
theorem folded_balanced_reversal_absoluteSites
    (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hbal : (d.block k).topSize = (d.block k).bottomSize)
    (μ ν : Fin (p + q) → ℤ)
    (hμ : foldedUnitaryWeight μ = d.lowestWeight)
    (hν : foldedUnitaryWeight ν = (d.reversed k).lowestWeight) :
    absoluteSites ν = absoluteSites μ := by
  have he := congrArg (Multiset.map (fun x : ℝ ↦ |x|))
    (unitaryDatum_reversed_shiftedSites d k hd hbal)
  rw [← hμ, ← hν, foldedUnitaryWeight_absolute_shiftedSites,
    foldedUnitaryWeight_absolute_shiftedSites] at he
  exact (Multiset.map_injective (show Function.Injective (fun k : ℕ ↦ (k : ℝ)) from
    Nat.cast_injective)) he

/-- The same original-site identity for every valid parallelogram block. -/
theorem folded_parallelogram_reversal_absoluteSites
    (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (μ ν : Fin (p + q) → ℤ)
    (hμ : foldedUnitaryWeight μ = d.lowestWeight)
    (hν : foldedUnitaryWeight ν = (d.reversed k).lowestWeight) :
    absoluteSites ν = absoluteSites μ := by
  apply folded_balanced_reversal_absoluteSites d k hd _ μ ν hμ hν
  have h := (hd.1 k).2.1
  rcases hk with hk | hk <;> simpa only [hk] using h

end ClassicalFPP.SectionFour
