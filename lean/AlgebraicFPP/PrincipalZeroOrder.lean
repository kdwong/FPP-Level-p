import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenLineRows
import AlgebraicFPP.SpinRetainedRanks
import AlgebraicFPP.OrthogonalTailEntries
import AlgebraicFPP.SpinZeroDimensions

/-! Identification of the zero coordinates with the two tails and the additional real axis. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP.SectionSeven
open Axes

variable {a b m n c d ε δ : ℕ} {α : Weight a} {β : Weight b}


theorem zero_order_all {ι : Type} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, u i = 0) :
    ∃ j : Fin (zeroSet u).card ≃ ι, ∀ i, j i = (zeroEnum u i).val := by
  let f : ↥(zeroSet u) ≃ ι :=
    ⟨Subtype.val,fun i ↦ ⟨i,by simp [zeroSet,hu]⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  exact ⟨(zeroEnum u).trans f,fun _ ↦ rfl⟩

local notation "C₀" => contents α β ε δ

theorem zero_order_tail (hm : m ≤ a) (hn : n ≤ b)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (h₁ : m = zeroRank α β ε δ) (h₂ : n = zeroRank β α δ ε) :
    ∃ j : Fin (zeroSet (C₀)).card ≃ FullIndex m n ε δ,
      ∀ i, Sum.map (tailSlots hm hn) id (j i) = (zeroEnum (C₀) i).val := by
  let f : FullIndex m n ε δ → FullIndex a b ε δ := Sum.map (tailSlots hm hn) id
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((tailSlots hm hn).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hz : ∀ i, f i ∈ zeroSet (C₀) := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases i with (i|j)|k
    · exact (zero_iff_tail ha hb he hd (tailIndex hm i)).mpr
        (by rw [← h₁]; exact (tailIndex_range hm _).mp ⟨i,rfl⟩)
    · exact (zero_iff_tail hb ha hd he (tailIndex hn j)).mpr
        (by rw [← h₂]; exact (tailIndex_range hn _).mp ⟨j,rfl⟩)
    · rfl
  let g : FullIndex m n ε δ → ↥(zeroSet (C₀)) := fun i ↦ ⟨f i,hz i⟩
  have hi : Function.Injective g := fun _ _ h ↦ hf (congrArg Subtype.val h)
  have hc : Fintype.card (FullIndex m n ε δ) = Fintype.card ↥(zeroSet (C₀)) := by
    simp only [FullIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
      Fintype.card_coe,zero_card ha hb he hd,h₁,h₂]
  let w := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩)
  exact ⟨(zeroEnum (C₀)).trans w.symm,fun i ↦ congrArg Subtype.val (w.apply_symm_apply _)⟩

#print axioms zero_order_all
#print axioms zero_order_tail
end ClassicalFPP.SectionSeven
