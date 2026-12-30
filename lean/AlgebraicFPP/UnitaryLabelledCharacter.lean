import AlgebraicFPP.UnitarySlotLabels

/-! A blockwise infinitesimal character retains the labels of the inducing Levi. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} {I : Type} [Fintype I] (B : UnitaryBlockDatum p q) (s : ℝ)
  (c v : I → ℝ)

/-- The infinitesimal character in the compact chamber with the
individual general linear factors still distinguished. -/
def LabelledCharacter (u : Fin p ⊕ Fin q → ℝ) : Prop :=
  ∃ e : B.SplitSlot ≃ (Fin p ⊕ Fin q),
    (∀ i, Sum.elim B.topBlock B.bottomBlock (e i) = i.1) ∧
    ∀ i, u (e i) = (B.block i.1).content + B.splitExponent i

/-- A realization on a union of entire content fibres gives every
multiplicity in the ambient coordinates. -/
theorem slot_labels (hB : B.IsValid) (j : Fin p ⊕ Fin q → I)
    (hj : Function.Injective j)
    (hclosed : ∀ x i, c i = c (j x) → i ∈ Set.range j)
    (hc : ∀ x, c (j x) = (B.block (Sum.elim B.topBlock B.bottomBlock x)).content - s)
    (hu : B.LabelledCharacter (fun x ↦ v (j x) + s)) :
    Nonempty (B.SlotLabels s c v) := by
  obtain ⟨e,he,hu⟩ := hu
  have h (i : B.SplitSlot) : c (j (e i)) = (B.block i.1).content - s := by
    rw [hc,he]
  refine ⟨⟨j ∘ e,hj.comp e.injective,h,?_,?_⟩⟩
  · intro i
    change v (j (e i)) - c (j (e i)) = _
    rw [h]
    have hi := hu i
    dsimp only at hi
    linarith
  intro k i hi
  let t : B.SplitSlot := ⟨k,⟨0,(hB.1 k).1⟩⟩
  obtain ⟨x,hx⟩ := hclosed (e t) i (hi.trans (h t).symm)
  obtain ⟨w,rfl⟩ := e.surjective x
  exact ⟨w,hx⟩

end UnitaryBlockDatum
end ClassicalFPP
