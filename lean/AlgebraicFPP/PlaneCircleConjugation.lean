import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneComplexAxes

/-! The compact raising operators in the real plane basis. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
open Axes
variable {s t : ℂ} (hs : s*s = -1) (ht : t*t = -1)

variable (C : Matˣ)

def change : Mat →ₗ⁅ℂ⁆ Mat where
  toFun x := C.val * x * C.inv
  map_add' x y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c x := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl
  map_lie' {x y} := by
    have e (x y : Mat) : C.val * x * C.inv * (C.val * y * C.inv) = C.val * (x*y) * C.inv := by
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc (C.val*x) C.inv C.val,
        C.inv_val,Matrix.mul_one,Matrix.mul_assoc C.val x]
    rw [Ring.lie_def,Ring.lie_def,Matrix.mul_sub,Matrix.sub_mul,e,e]

theorem change_eq {x y : Mat} (h : C.val * x = y * C.val) : change C x = y := by
  change C.val * x * C.inv = _
  rw [h,Matrix.mul_assoc,C.val_inv,Matrix.mul_one]

theorem surj_change : Function.Surjective (change C) := by
  intro y
  exact ⟨C.inv * y * C.val,change_eq _ (by
    rw [← Matrix.mul_assoc,←Matrix.mul_assoc,C.val_inv,Matrix.one_mul])⟩

theorem inj_change : Function.Injective (change C) := by
  have h (x : Mat) : C.inv * change C x * C.val = x := by
    change C.inv * (C.val * x * C.inv) * C.val = _
    rw [←Matrix.mul_assoc,← Matrix.mul_assoc,C.inv_val,Matrix.one_mul,Matrix.mul_assoc,C.inv_val,Matrix.mul_one]
  exact Function.LeftInverse.injective (f := change C) (g := fun x ↦ C.inv * x * C.val) h

theorem duality_X : Xᵀ * duality = -(duality * X) := by
  simp [X,duality,E,transpose_sub,transpose_single,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_add,Matrix.add_mul] <;> abel

theorem duality_U : Uᵀ * duality = -(duality * U) := by
  simp [U,duality,E,transpose_sub,transpose_single,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_add,Matrix.add_mul] <;> abel

include hs ht in
theorem compact_change (he : C.val = basis s t) (x : Mat)
    (hx : xᵀ * duality = -(duality * x)) : (change C x)ᵀ = -(change C x) := by
  have h : change C x * C.val = C.val * x := by
    change (C.val * x * C.inv) * C.val = _
    rw [Matrix.mul_assoc,C.inv_val,Matrix.mul_one]
  have E₀ : C.valᵀ * (change C x)ᵀ * C.val = C.valᵀ * (-(change C x)) * C.val := by
    rw [←transpose_mul,h,transpose_mul,Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_assoc,h,←Matrix.mul_assoc C.valᵀ C.val,he,gram hs ht,Matrix.mul_smul,
      Matrix.smul_mul,hx,smul_neg]
  have ec : C.invᵀ * C.valᵀ = 1 := by rw [←transpose_mul,C.val_inv,transpose_one]
  have hc := congrArg (fun W ↦ C.invᵀ * W * C.inv) E₀
  simp only [← Matrix.mul_assoc,ec,Matrix.one_mul] at hc
  rwa [Matrix.mul_assoc _ C.val C.inv,Matrix.mul_assoc _ C.val C.inv,C.val_inv,
    Matrix.mul_one,Matrix.mul_one] at hc

#print axioms compact_change
end ClassicalFPP.SectionSeven.PlaneExchange
