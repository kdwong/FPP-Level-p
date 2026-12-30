import ClassicalFPP.RetainedLieResults
import Mathlib.Algebra.Lie.Semisimple.Basic

noncomputable section
open scoped TensorProduct ComplexConjugate
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ABPTV.Complexification

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
local notation "L" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "Ideals" => LieIdeal ℂ (ℂ ⊗[ℝ] g)

/-- The conjugate of a complex Lie ideal for the canonical real structure. -/
def conjugate (J : Ideals) : Ideals where
  carrier := {z | σ z ∈ J}
  zero_mem' := by change σ 0 ∈ J; rw [map_zero]; exact J.zero_mem
  add_mem' {x y} hx hy := by
    change σ (x + y) ∈ J
    rw [map_add]
    exact J.add_mem hx hy
  smul_mem' a x hx := by
    change σ (a • x) ∈ J
    rw [complexificationConjugation_smul]
    exact J.smul_mem _ hx
  lie_mem {x y} hy := by
    change σ ⁅x,y⁆ ∈ J
    rw [(σ).map_lie]
    exact J.lie_mem hy

theorem mem_conjugate (J : Ideals) (z : L) : z ∈ conjugate J ↔ σ z ∈ J := Iff.rfl

@[simp] theorem conjugate_twice (J : Ideals) : conjugate (conjugate J) = J := by
  ext z
  rw [mem_conjugate,mem_conjugate,complexificationConjugation_involutive]

theorem conjugate_mono {J K : Ideals} (h : J ≤ K) : conjugate J ≤ conjugate K := by
  intro z hz
  exact h (show σ z ∈ J from hz)

/-- Complex conjugation acts as an order involution on the ideal lattice. -/
def conjugation (g : Type) [LieRing g] [LieAlgebra ℝ g] :
    LieIdeal ℂ (ℂ ⊗[ℝ] g) ≃o LieIdeal ℂ (ℂ ⊗[ℝ] g) where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_twice
  right_inv := conjugate_twice
  map_rel_iff' := by
    intro J K
    constructor
    · intro h
      simpa only [conjugate_twice] using conjugate_mono
        (show conjugate J ≤ conjugate K from h)
    exact conjugate_mono

theorem conjugate_sup (J K : Ideals) : conjugate (J ⊔ K) = conjugate J ⊔ conjugate K :=
  (conjugation g).map_sup _ _

theorem conjugate_inf (J K : Ideals) : conjugate (J ⊓ K) = conjugate J ⊓ conjugate K :=
  (conjugation g).map_inf _ _

/-- The inverse image of a complex ideal under the real inclusion. -/
def realIdeal (J : Ideals) : LieIdeal ℝ g where
  toSubmodule := (J.toSubmodule.restrictScalars ℝ).comap
    (TensorProduct.mk ℝ ℂ g 1)
  lie_mem {x y} hy := by
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅x,y⁆ ∈ J
    have h : ⁅(1 : ℂ) ⊗ₜ[ℝ] x,(1 : ℂ) ⊗ₜ[ℝ] y⁆ ∈ J :=
      J.lie_mem (show (1 : ℂ) ⊗ₜ[ℝ] y ∈ J from hy)
    simpa [LieAlgebra.ExtendScalars.bracket_tmul] using h

theorem mem_realIdeal (J : Ideals) (x : g) :
    x ∈ realIdeal J ↔ (1 : ℂ) ⊗ₜ[ℝ] x ∈ J := Iff.rfl

theorem eq_top_of_realIdeal_eq_top (J : Ideals) (h : realIdeal J = ⊤) : J = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact J.zero_mem
  | tmul a x =>
    have hx := (mem_realIdeal J x).mp (by rw [h]; trivial)
    have ht := J.smul_mem a hx
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at ht
    exact ht
  | add x y hx hy => exact J.add_mem hx hy

end ClassicalFPP.ABPTV.Complexification
