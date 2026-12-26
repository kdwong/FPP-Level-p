import ClassicalFPP.SectionSixFilledAxes
import ClassicalFPP.SectionSixAxisSigns

/-! The bilinear form and the two defining representations in the split frame. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

namespace IntegralDatum
variable (R : IntegralDatum)

abbrev LargeSpace := R.LargeAxis → ℂ

/-- The bilinear dual of the positive isotropic vector is the negative
one and conversely. Every real basis vector is its own dual. -/
def dualAxis : R.Axis → R.Axis
  | .inl (.inl i) => R.minusAxis i
  | .inl (.inr i) => R.plusAxis i
  | .inr i => R.realAxis i

theorem dualAxis_involutive : Function.Involutive R.dualAxis := by
  rintro ((i | i) | i) <;> rfl

def smallForm : LinearMap.BilinForm ℂ R.SmallSpace :=
  (Pi.basisFun ℂ R.Axis).constr ℂ (fun a ↦ (Pi.basisFun ℂ R.Axis).coord (R.dualAxis a))

theorem smallForm_basis (a : R.Axis) :
    R.smallForm (Pi.basisFun ℂ _ a) = (Pi.basisFun ℂ R.Axis).coord (R.dualAxis a) :=
  (Pi.basisFun ℂ _).constr_basis ℂ _ _

theorem smallForm_real (i : Fin R.f) :
    R.smallForm (Pi.basisFun ℂ _ (R.realAxis i)) = R.lineDual i :=
  R.smallForm_basis _

theorem smallForm_pair (a b : R.Axis) :
    R.smallForm (Pi.basisFun ℂ _ a) (Pi.basisFun ℂ _ b) =
      if R.dualAxis a = b then 1 else 0 := by
  rw [smallForm_basis]
  simp [Basis.coord_apply, Pi.single_apply, eq_comm]

theorem smallForm_symm : R.smallForm.IsSymm := by
  have he : R.smallForm = R.smallForm.flip := by
    apply (Pi.basisFun ℂ R.Axis).ext
    intro a
    apply (Pi.basisFun ℂ R.Axis).ext
    intro b
    change _ = R.smallForm (Pi.basisFun ℂ _ b) (Pi.basisFun ℂ _ a)
    rw [smallForm_pair, smallForm_pair]
    exact if_congr (R.dualAxis_involutive.eq_iff.trans eq_comm) rfl rfl
  exact ⟨fun x y ↦ by simpa using LinearMap.congr_fun (LinearMap.congr_fun he x) y⟩

def largeLines : (Fin R.f → ℂ) →ₗ[ℂ] R.LargeSpace where
  toFun v := Sum.elim (R.includeLines v) 0
  map_add' v w := by funext a; cases a <;> simp
  map_smul' c v := by funext a; cases a <;> simp

theorem largeLines_injective : Function.Injective R.largeLines := by
  intro x y h
  exact funext fun i ↦ congrFun h (.inl (R.realAxis i))

theorem largeLines_basis (i : Fin R.f) :
    R.largeLines (Pi.basisFun ℂ _ i) = Pi.basisFun ℂ R.LargeAxis (.inl (R.realAxis i)) := by
  funext a
  cases a with
  | inl a =>
    change R.includeLines (Pi.basisFun ℂ _ i) a = _
    rw [includeLines_basis]
    simp [Pi.basisFun_apply, Pi.single_apply]
  | inr a => simp [largeLines, Pi.basisFun_apply]

end IntegralDatum
end ClassicalFPP.SectionSix
