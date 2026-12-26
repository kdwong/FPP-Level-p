import ClassicalFPP.PairedSplitEigenCoordinates
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring

/-! The bilinear form in the prescribed paired split eigencoordinates. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP

variable {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- An anti-isometric involution turns the two equal defining forms
into the positive-negative dual pairing, retaining the residual form. -/
theorem pairedSplitEigenCoordinates_form
    (B : LinearMap.BilinForm ℂ V) (C : LinearMap.BilinForm ℂ Z)
    (D : Module.End ℂ V) (hD : ∀ v, D (D v) = v)
    (hAnti : ∀ v w, B (D v) (D w) = -B v w) (v w : V × Z × V) :
    let E := pairedSplitEigenCoordinates (Z := Z) D hD
    B v.1 w.1 + C v.2.1 w.2.1 + B v.2.2 w.2.2 =
      B (E v).1 (E w).2.2 + C (E v).2.1 (E w).2.1 + B (E v).2.2 (E w).1 := by
  intro E
  change B v.1 w.1 + C v.2.1 w.2.1 + B v.2.2 w.2.2 =
    B ((1 / 2 : ℂ) • (v.1 + D v.2.2)) (w.1 - D w.2.2) + C v.2.1 w.2.1 +
      B (v.1 - D v.2.2) ((1 / 2 : ℂ) • (w.1 + D w.2.2))
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, hAnti]
  ring

end ClassicalFPP
