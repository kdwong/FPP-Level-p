import AlgebraicFPP.Symplectic.QuaternionicRows
import ClassicalFPP.UnitaryBlockData
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The two compact rows of a translated unitary block datum. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

/-- The pairs and the unmatched coordinates of Wong, Definition 4.7.
The common translation t acts only on the compact parameter. -/
def CartanData.Describes {p q} (f : CartanData) (t : ℝ) (d : UnitaryBlockDatum p q) : Prop :=
  (∀ z, z ∈ f.pairs ↔ ∃ k, ∃ l : Fin (min (d.block k).topSize (d.block k).bottomSize),
    (d.block k).content = z.1 + t ∧ (d.block k).exponent l = z.2) ∧
  ∀ k, (d.block k).topSize ≠ (d.block k).bottomSize →
    (d.block k).content - t ∈ f.upper + f.lower

namespace SiegelBlocks

theorem row_sizes (b : UnitaryBlock) (hb : b.IsValid) :
    b.topSize = b.bottomSize ∨ b.topSize + 1 = b.bottomSize ∨ b.bottomSize + 1 = b.topSize := by
  have h := hb.2.1
  cases hs : b.shape <;> simp only [hs] at h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid) (t : ℝ)

abbrev Matched := Σ k : Fin d.length, Fin (min (d.block k).topSize (d.block k).bottomSize)

def label (k : Fin d.length) : ℝ := (d.block k).content - t

def pair (i : Matched d) : ℝ × ℝ := (label d t i.1,(d.block i.1).exponent i.2)

include hd in
theorem label_strictMono : StrictMono (label d t) :=
  fun _ _ h ↦ sub_lt_sub_right (hd.2.1 h) t

/-- Each pair uses one coordinate of each row. A trapezoidal block
contributes its one remaining coordinate to the longer row. -/
def cartan : CartanData where
  upper := (Finset.univ.filter fun k ↦ (d.block k).bottomSize < (d.block k).topSize).val.map
    (label d t)
  lower := (Finset.univ.filter fun k ↦ (d.block k).topSize < (d.block k).bottomSize).val.map
    (label d t)
  pairs := Finset.univ.val.map (pair d t)
  disjoint := by
    intro x hu hl
    obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp hl
    obtain rfl := (label_strictMono d hd t).injective he
    exact lt_asymm (Finset.mem_filter.mp (Finset.mem_val.mp hk)).2
      (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
  dominant := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (hd.1 i.1).2.2.2 i.2

theorem describes : (cartan d hd t).Describes t d := by
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
      exact ⟨i.1,i.2,(sub_add_cancel _ _).symm,rfl⟩
    · rintro ⟨k,l,hk,hl⟩
      refine Multiset.mem_map.mpr ⟨⟨k,l⟩,Finset.mem_univ _,?_⟩
      exact Prod.ext (sub_eq_iff_eq_add.mpr hk) hl
  · intro k hn
    apply Multiset.mem_add.mpr
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inr (Multiset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
    · exact Or.inl (Multiset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)

theorem count_map {ι A : Type} [DecidableEq A] (s : Finset ι) (g : ι → A) (x : A) :
    (s.val.map g).count x = ∑ i ∈ s, if x = g i then (1 : ℕ) else 0 := by
  rw [Multiset.count_map,Finset.sum_boole,Nat.cast_id]
  rfl

theorem sum_by_block {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι → κ) (m : κ → ℕ) (h : ∀ k, (Finset.univ.filter fun i ↦ a i = k).card = m k)
    (F : κ → ℕ) : ∑ i, F (a i) = ∑ k, m k * F k := by
  rw [← Finset.sum_fiberwise' Finset.univ a F]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const,h,smul_eq_mul]

private theorem matched_count (x : ℝ) :
    ((Finset.univ.val.map (pair d t)).map Prod.fst).count x =
      ∑ k, min (d.block k).topSize (d.block k).bottomSize *
        (if x = label d t k then (1 : ℕ) else 0) := by
  rw [Multiset.map_map,count_map,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ _ : Fin (min (d.block k).topSize (d.block k).bottomSize),
    if x = label d t k then (1 : ℕ) else 0) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

/-- Both row identities hold with multiplicities, including when a row is empty. -/
theorem rows {c : Fin p ⊕ Fin q → ℝ}
    (ht : ∀ i, c (.inl i) = label d t (d.topBlock i))
    (hb : ∀ j, c (.inr j) = label d t (d.bottomBlock j)) : (cartan d hd t).Rows c := by
  constructor
  · apply Multiset.ext.mpr
    intro x
    unfold CartanData.top
    simp only [cartan,Multiset.count_add,matched_count,count_map,Finset.sum_filter,
      Function.comp_apply,ht]
    rw [sum_by_block d.topBlock (fun k ↦ (d.block k).topSize) hd.2.2.1
      (fun k ↦ if x = label d t k then 1 else 0),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h := row_sizes _ (hd.1 k)
    by_cases he : x = label d t k <;> simp only [he,↓reduceIte,mul_one,mul_zero] <;>
      (try split_ifs) <;> omega
  · apply Multiset.ext.mpr
    intro x
    unfold CartanData.bottom
    simp only [cartan,Multiset.count_add,matched_count,count_map,Finset.sum_filter,
      Function.comp_apply,hb]
    rw [sum_by_block d.bottomBlock (fun k ↦ (d.block k).bottomSize) hd.2.2.2.1
      (fun k ↦ if x = label d t k then 1 else 0),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h := row_sizes _ (hd.1 k)
    by_cases he : x = label d t k <;> simp only [he,↓reduceIte,mul_one,mul_zero] <;>
      (try split_ifs) <;> omega

end SiegelBlocks
end ClassicalFPP.SectionFive
