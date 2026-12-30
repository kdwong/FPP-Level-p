import AlgebraicFPP.Symplectic.SiegelBlockShape

/-! Existence of the oriented block at a fixed content value. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

/-- The multiplicities, content and orientation of a unitary block
corresponding to a single content of the quaternionic rows. -/
structure AtContent (α : Weight p) (β : Weight q) (x : ℝ) (a : UnitaryBlock) : Prop where
  valid : a.IsValid
  top : a.topSize = equal (atRow α β) x
  bottom : a.bottomSize = equal (atRow β α) x
  value : a.content - offset p q = x
  orientation : ∀ b ∈ sites α β, content (sites α β) b = x →
    2 * a.orientationOffset = deviation α β x b

private def initial (r s : ℕ) (m : ℤ) (t : UnitaryBlockShape) : UnitaryBlock :=
  ⟨r,s,m,t,fun _ ↦ 0⟩

private theorem initial_valid {r s : ℕ} (m : ℤ) (t : UnitaryBlockShape) (h : 0 < r+s)
    (ht : match t with
      | .rectangle | .parallelogramPlus | .parallelogramMinus => r = s
      | .trapezoid => r+1 = s ∨ s+1 = r) :
    (initial r s m t).IsValid :=
  ⟨h,ht,fun _ _ _ ↦ le_rfl,fun _ ↦ le_rfl⟩

theorem exists_block (ha : Antitone α) (hb : Antitone β)
    (x : ℝ) (hm : x ∈ Set.range (quaternionicContentCoordinates α β)) :
    ∃ a, AtContent α β x a := by
  obtain ⟨⟨b,hb',hx⟩,hpos⟩ := on_row hm
  obtain ⟨m,hm⟩ := integral_double hx
  let r := equal (atRow α β) x
  let s := equal (atRow β α) x
  have H : ∃ t, (initial r s m t).IsValid ∧
      2 * (initial r s m t).orientationOffset = deviation α β x b := by
    rcases shape ha hb hb' hx with ⟨e,h|h|h⟩|⟨e,h⟩
    · exact ⟨.rectangle,initial_valid m .rectangle hpos e,
        by rw [h]; norm_num [initial,UnitaryBlock.orientationOffset]⟩
    · exact ⟨.parallelogramPlus,initial_valid m .parallelogramPlus hpos e,
        by rw [h]; norm_num [initial,UnitaryBlock.orientationOffset]⟩
    · exact ⟨.parallelogramMinus,initial_valid m .parallelogramMinus hpos e,
        by rw [h]; norm_num [initial,UnitaryBlock.orientationOffset]⟩
    · exact ⟨.trapezoid,initial_valid m .trapezoid hpos e,
        by rw [h]; norm_num [initial,UnitaryBlock.orientationOffset]⟩
  obtain ⟨t,ht,he⟩ := H
  refine ⟨initial r s m t,ht,rfl,rfl,sub_eq_iff_eq_add.mpr hm,?_⟩
  intro a ha' hv
  exact he.trans (deviation_eq ha hb hb' ha' (hx.trans hv.symm) x)

end SiegelBlocks
end ClassicalFPP.SectionFive
