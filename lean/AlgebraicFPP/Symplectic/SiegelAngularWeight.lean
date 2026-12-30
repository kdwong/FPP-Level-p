import AlgebraicFPP.Symplectic.SiegelFineOrder
import AlgebraicFPP.Symplectic.RowSlots
import AlgebraicFPP.UnitaryAngularWeight

/-! The angular character of a unitary block after removing the Siegel determinant. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.SiegelBlocks
open SectionFour

variable {p q : ℕ} {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} 
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-((p+q+1 : ℕ) : ℤ)))


open Rows SymplecticSum
include hd hw

theorem angular_weight (j : Fin p ⊕ Fin q) :
    Rows.compactWeight α β j = (d.angularWeight j : ℂ) := by
  let D := translateUnitaryDatum d ((p+q+1 : ℕ) : ℤ)
  have hv : D.IsValid := (translateUnitaryDatum_valid_iff d _).mpr hd
  have he : D.lowestWeight = quaternionicUnitaryWeight α β := by
    unfold D
    rw [translateUnitaryDatum_lowestWeight,hw,translateUnitaryWeight_add,
      neg_add_cancel,translateUnitaryWeight_zero]
  let l := label D (offset p q)
  have hl : StrictMono l := label_strictMono D hv _
  have ht : ∀ i, atRow α β i = l (d.topBlock i) := top_site α β hv he
  have hb : ∀ i, atRow β α i = l (d.bottomBlock i) := bottom_site α β hv he
  cases j with
  | inl i =>
    change ((shifted α β i : ℝ) : ℂ) = _
    obtain ⟨h₁,_,h₂⟩ := row_counts _ d.bottomBlock (fun k ↦ (d.block k).bottomSize)
      hd.2.2.2.1 _ hl hb (d.topBlock i)
    have h := d.angularWeight_top i
    rw [hw] at h
    simp only [UnitaryBlockDatum.noncompactShift,if_true,h₁,h₂,
      translateUnitaryWeight,quaternionicUnitaryWeight] at h
    push_cast at h
    apply congrArg Complex.ofReal
    rw [shifted,ht]
    linarith only [h]
  | inr i =>
    change ((shifted β α i : ℝ) : ℂ) = _
    obtain ⟨h₁,_,h₂⟩ := row_counts _ d.topBlock (fun k ↦ (d.block k).topSize)
      hd.2.2.1 _ hl ht (d.bottomBlock i)
    have h := d.angularWeight_bottom i
    rw [hw] at h
    simp only [UnitaryBlockDatum.noncompactShift,Bool.false_eq_true,if_false,h₁,h₂,
      translateUnitaryWeight,quaternionicUnitaryWeight] at h
    push_cast at h
    apply congrArg Complex.ofReal
    rw [shifted,hb]
    linarith only [h]

end ClassicalFPP.SectionFive.SiegelBlocks
