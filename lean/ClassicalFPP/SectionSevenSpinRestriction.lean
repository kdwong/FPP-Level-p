import ClassicalFPP.SectionSevenSpinComponent
import ClassicalFPP.SectionSevenLiftedOrientation

/-! Restriction to the inverse image of the positive determinant
subgroup in the spin Levi. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix Representation

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (hn : 0 < n) (p : K →* GLPos (Fin n) ℝ)

local notation "S" => spinGroup (splitForm n)
local notation "π" => spinVectorAction (splitForm n)

/-- The inverse image of a group mapped into the positive
general linear subgroup. The projection is the vector action,
so this definition does not impose a choice of lift on its elements. -/
def spinPullback : Subgroup (K × S) where
  carrier := {x | π x.2 = π (positiveLift n hn (p x.1))}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change π x.2 = π (positiveLift n hn (p x.1)) at hx
    change π y.2 = π (positiveLift n hn (p y.1)) at hy
    change π (x.2*y.2) = π (positiveLift n hn (p (x.1*y.1)))
    rw [map_mul, hx, hy, map_mul, map_mul, map_mul]
  inv_mem' := by
    intro x hx
    change π x.2 = π (positiveLift n hn (p x.1)) at hx
    change π x.2⁻¹ = π (positiveLift n hn (p x.1⁻¹))
    rw [map_inv, hx, map_inv, map_inv, map_inv]

def compactLift : K →* spinPullback hn p where
  toFun k := ⟨(k, positiveLift n hn (p k)), rfl⟩
  map_one' := Subtype.ext (Prod.ext rfl (by simp))
  map_mul' a b := Subtype.ext (Prod.ext rfl (by simp))

theorem spinPullback_action (τ : Representation ℂ (spinPullback hn p) V)
    (genuine : ∀ x : spinPullback hn p, x.val.1 = 1 →
      (x.val.2 : CliffordAlgebra (splitForm n)) = -1 → τ x = -1) :
    LiftedAction (τ.comp (compactLift hn p)) τ := by
  refine ⟨fun k ↦ ⟨compactLift hn p k, rfl⟩, ?_⟩
  intro x
  let k := x.val.1
  let y := compactLift hn p k
  let t := x * y⁻¹
  have he : π t.val.2 = 1 := by
    change π (x.val.2 * (positiveLift n hn (p x.val.1))⁻¹) = 1
    rw [map_mul, map_inv, show π x.val.2 = _ from x.property, mul_inv_cancel]
  have ht : t.val.1 = 1 := mul_inv_cancel k
  have hy : t*y = x := inv_mul_cancel_right x y
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨k, ?_⟩
  change τ x = τ y ∨ τ x = -τ y
  rcases coe_eq_one_or_neg_one_of_spinVectorAction_eq_one (splitForm n)
      (splitForm_nondegenerate n) _ he with h | h
  · have h1 : t = 1 := Subtype.ext (Prod.ext ht (Subtype.ext h))
    exact Or.inl (congrArg τ (hy.symm.trans (by rw [h1, one_mul])))
  exact Or.inr (by rw [← hy, map_mul, genuine t ht h, neg_one_mul])

end ClassicalFPP.SectionSeven
