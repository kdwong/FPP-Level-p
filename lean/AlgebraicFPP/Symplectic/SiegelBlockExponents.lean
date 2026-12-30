import AlgebraicFPP.Symplectic.SiegelBlockLowest
import AlgebraicFPP.Symplectic.SiegelBlockSites
import AlgebraicFPP.Symplectic.ParameterEnumeration
import Mathlib.Data.Fin.Tuple.Sort

/-! Nonnegative split exponents with prescribed multiplicities, sorted in each block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

private theorem centre_count (f : CartanData) (x : ℝ) :
    (f.pairs.map Prod.fst).count x = min (f.top.count x) (f.bottom.count x) := by
  simp only [CartanData.top,CartanData.bottom,Multiset.count_add]
  by_cases h : x ∈ f.upper
  · rw [Multiset.count_eq_zero.mpr (f.disjoint x h),zero_add,min_eq_right (Nat.le_add_left _ _)]
  · rw [Multiset.count_eq_zero.mpr h,zero_add,min_eq_left (Nat.le_add_left _ _)]

private theorem match_pairs {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    {f : CartanData} (hf : f.Rows (quaternionicContentCoordinates α β)) :
    ∃ g : Matched d → ℝ, (∀ i, 0 ≤ g i) ∧
      f.pairs = Finset.univ.val.map (fun i ↦ (label d (offset p q) i.1,g i)) := by
  let t := offset p q
  have h := block_rows α β hd he
  have h₁ : f.pairs.map Prod.fst = (cartan d hd t).pairs.map Prod.fst := by
    apply Multiset.ext.mpr
    intro x
    rw [centre_count,centre_count,hf.1,hf.2,h.1,h.2]
  change f.pairs.map Prod.fst = (Finset.univ.val.map (pair d t)).map Prod.fst at h₁
  rw [Multiset.map_map] at h₁
  obtain ⟨g,hg⟩ := enumerate_parameters (fun i : Matched d ↦ label d t i.1)
    Finset.univ f.pairs h₁
  refine ⟨g,fun i ↦ ?_,hg⟩
  apply f.dominant (label d t i.1,g i)
  rw [hg]
  exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem arrange {d : UnitaryBlockDatum p q} (g : Matched d → ℝ) :
    ∃ σ : Equiv.Perm (Matched d), (∀ i, (σ i).1 = i.1) ∧ ∀ k : Fin d.length,
      Antitone (fun i : Fin (min (d.block k).topSize (d.block k).bottomSize) ↦ g (σ ⟨k,i⟩)) := by
  let f := fun (k : Fin d.length)
    (i : Fin (min (d.block k).topSize (d.block k).bottomSize)) ↦ -g ⟨k,i⟩
  refine ⟨Equiv.sigmaCongrRight (fun k ↦ Tuple.sort (f k)),fun _ ↦ rfl,?_⟩
  intro k i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (f k) hij)

/-- Every prescribed split parameter over the rows can be ordered
inside each unitary block without changing its compact type. -/
theorem assign_exponents {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    {f : CartanData} (hf : f.Rows (quaternionicContentCoordinates α β)) :
    ∃ (a : UnitaryBlockDatum p q) (ha : a.IsValid),
      a.lowestWeight = quaternionicUnitaryWeight α β ∧ (cartan a ha (offset p q)).pairs = f.pairs := by
  obtain ⟨g,hg,hpairs⟩ := match_pairs hd he hf
  obtain ⟨σ,hσ,hs⟩ := arrange g
  let a : UnitaryBlockDatum p q :=
    { d with block := fun k ↦ { d.block k with exponent := fun i ↦ g (σ ⟨k,i⟩) } }
  have ha : a.IsValid := by
    refine ⟨fun k ↦ ?_,hd.2⟩
    exact ⟨(hd.1 k).1,(hd.1 k).2.1,hs k,fun i ↦ hg (σ ⟨k,i⟩)⟩
  refine ⟨a,ha,he,?_⟩
  let G (i : Matched d) := (label d (offset p q) i.1,g i)
  have hh : (fun i : Matched d ↦ (label d (offset p q) i.1,g (σ i))) = G ∘ σ :=
    funext fun i ↦ Prod.ext (congrArg (label d (offset p q)) (hσ i).symm) rfl
  change Finset.univ.val.map (fun i : Matched d ↦ (label d (offset p q) i.1,g (σ i))) = _
  rw [hh,hpairs]
  apply Multiset.ext.mpr
  intro z
  rw [count_map,count_map]
  exact Equiv.sum_comp σ (fun i ↦ if z = G i then (1 : ℕ) else 0)

end SiegelBlocks
end ClassicalFPP.SectionFive
