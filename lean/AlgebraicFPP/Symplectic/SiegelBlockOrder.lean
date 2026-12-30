import AlgebraicFPP.Symplectic.SiegelBlockAtContent
import Mathlib.Data.Finset.Sort

/-! The order of the distinct contents and their occurrences in the two compact rows. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

/-- The content of a block is translated by the common half sum.
Both rows are indexed by this single ordered set of contents. -/
structure Oriented (α : Weight p) (β : Weight q) (d : UnitaryBlockDatum p q) : Prop where
  increasing : StrictMono (label d (offset p q))
  top : ∀ i, atRow α β i = label d (offset p q) (d.topBlock i)
  bottom : ∀ j, atRow β α j = label d (offset p q) (d.bottomBlock j)
  blocks : ∀ k, AtContent α β (label d (offset p q) k) (d.block k)

theorem exists_oriented (ha : Antitone α) (hb : Antitone β) :
    ∃ d, Oriented α β d := by
  let c := quaternionicContentCoordinates α β
  let S := Finset.univ.image c
  let e := S.orderIsoOfFin rfl
  let x := S.orderEmbOfFin rfl
  let a := fun i ↦ e.symm ⟨c i,Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
  have h (i) : x (a i) = c i := congrArg Subtype.val (e.apply_symm_apply _)
  have hm (k : Fin S.card) : x k ∈ Set.range c := by
    have he : x k ∈ S := (e k).property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    exact ⟨i,hi⟩
  choose f hf using fun k ↦ exists_block ha hb (x k) (hm k)
  let d : UnitaryBlockDatum p q :=
    ⟨S.card,f,fun i ↦ a (.inl i),fun j ↦ a (.inr j)⟩
  have he : label d (offset p q) = x := funext fun k ↦ (hf k).value
  refine ⟨d,?_,?_,?_,?_⟩
  · rw [he]
    exact x.strictMono
  · intro i
    rw [he]
    exact (h (.inl i)).symm
  · intro j
    rw [he]
    exact (labels_right α β j).symm.trans (h (.inr j)).symm
  · intro k
    rw [he]
    exact hf k

namespace Oriented
variable {d : UnitaryBlockDatum p q} (h : Oriented α β d)

include h in
theorem top_size (k : Fin d.length) :
    (Finset.univ.filter fun i ↦ d.topBlock i = k).card = (d.block k).topSize := by
  rw [(h.blocks k).top,equal]
  simp only [h.top,h.increasing.injective.eq_iff]

include h in
theorem bottom_size (k : Fin d.length) :
    (Finset.univ.filter fun i ↦ d.bottomBlock i = k).card = (d.block k).bottomSize := by
  rw [(h.blocks k).bottom,equal]
  simp only [h.bottom,h.increasing.injective.eq_iff]

include h in
theorem levi_centre (k : Fin d.length) :
    Rows.centre α β (label d (offset p q) k) = d.leviContent k - ((p : ℝ) + q + 1) :=
  centre_of_rows α β d h.increasing h.top_size h.bottom_size h.top h.bottom k

end Oriented

end SiegelBlocks
end ClassicalFPP.SectionFive
