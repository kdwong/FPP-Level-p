import ClassicalFPP.UnitaryBlockInduction
import AlgebraicFPP.UnitaryBlockSpectrum

/-! Restriction of the full labelled Cartan parameter to a single unitary block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} {I : Type} [Fintype I] (B : UnitaryBlockDatum p q) (s : ℝ)
  (c v : I → ℝ)

/-- A labelling of the selected part of the fine Cartan by the split
coordinates of the given unitary datum. Here c denotes the unshifted
compact contents, v the fine parameter and s the common translation. -/
structure SlotLabels where
  index : B.SplitSlot → I
  injective : Function.Injective index
  content : ∀ i, c (index i) = (B.block i.1).content - s
  exponent : ∀ i, v (index i) - c (index i) = B.splitExponent i
  covers : ∀ k i, c i = (B.block k).content - s → i ∈ Set.range index

namespace SlotLabels
variable {B s c v} (L : B.SlotLabels s c v)

def slot (k : Fin B.length) (i : Fin ((B.block k).topSize + (B.block k).bottomSize)) : I :=
  L.index ⟨k,i⟩

theorem slot_injective (k : Fin B.length) : Function.Injective (L.slot k) := by
  intro i j hij
  have he : (⟨k,i⟩ : B.SplitSlot) = ⟨k,j⟩ := L.injective hij
  exact eq_of_heq (Sigma.mk.inj he).2

theorem fibre (hB : B.IsValid) (k : Fin B.length) :
    Finset.univ.filter (fun i ↦ c i = (B.block k).content - s) =
      Finset.univ.image (L.slot k) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro hi
    obtain ⟨⟨j,u⟩,rfl⟩ := L.covers k i hi
    have hj : (B.block j).content - s = (B.block k).content - s :=
      (L.content ⟨j,u⟩).symm.trans hi
    have he : j = k := hB.2.1.injective (by linarith)
    subst j
    exact ⟨u,rfl⟩
  rintro ⟨u,rfl⟩
  exact L.content ⟨k,u⟩

include L in
theorem sum_at_content (hB : B.IsValid) (k : Fin B.length) (f : ℝ → ℕ) :
    (∑ i, if c i = (B.block k).content - s then f (v i - c i) else 0) =
      ∑ u : Fin ((B.block k).topSize + (B.block k).bottomSize), f (B.splitExponent ⟨k,u⟩) := by
  rw [← Finset.sum_filter,L.fibre hB,Finset.sum_image (L.slot_injective k).injOn]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg f (L.exponent ⟨k,u⟩)

end SlotLabels

end UnitaryBlockDatum
end ClassicalFPP
