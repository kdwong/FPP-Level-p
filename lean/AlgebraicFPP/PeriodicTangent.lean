import AlgebraicFPP.WeightPointAction
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Integral degrees of a periodic semisimple direction. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct DirectSum ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (D : AlgebraicGroupLieAlgebra ℂ A)
local notation "T" => D.val.toLinearMap
local notation "E" => fun a : ℂ ↦ Module.End.maxGenEigenspace D.val.toLinearMap a
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)

/-- All the nonzero generalized eigenspaces of the regular action
have integral degree after multiplication by c. -/
def IntegralDegrees (c : ℂ) : Prop :=
  ∀ a : ℂ, ∀ v ∈ E a, v ≠ 0 → ∃ m : ℤ, c * a = (m : ℂ)

theorem degreePoint_pow_weight (t : ℝ) (m : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (z : ℂ) {v : V}
    (hv : letI := c; v ∈ (lieAction V D).maxGenEigenspace z) :
    pointRepresentation c (degreePoint D t ^ m) v =
      Complex.exp ((m : ℂ) * ((t : ℂ) * z)) • v := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [pow_succ',map_mul,Module.End.mul_apply,hm,map_smul]
    rw [show pointRepresentation c (degreePoint D t) v = _ from degreePoint_weight D t c z hv]
    rw [Nat.cast_succ,add_mul,one_mul,Complex.exp_add,mul_smul]

theorem integral_of_period (m : ℕ) (h : degreePoint D (2 * π) ^ m = 1) :
    IntegralDegrees D (-(m : ℂ) * Complex.I) := by
  intro a v hv hn
  have hw : v ∈ (lieAction A D).maxGenEigenspace a := by
    rw [regular_lieAction_eq_derivation D]
    exact hv
  have he := degreePoint_pow_weight D (2 * π) m (inferInstance : TauCeti.Comodule ℂ A A) a hw
  rw [h,map_one,Module.End.one_apply] at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp
    (smul_left_injective ℂ hn (he.symm.trans (one_smul ℂ v).symm))
  refine ⟨k,?_⟩
  push_cast at hk
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hπ) Complex.I_ne_zero)
  rw [mul_comm _ (k : ℂ),← hk]
  linear_combination -(m : ℂ) * (2 * (π : ℂ)) * a * Complex.I_sq

end ClassicalFPP.WeightLattice
