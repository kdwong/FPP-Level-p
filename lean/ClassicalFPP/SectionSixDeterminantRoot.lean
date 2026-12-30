import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The coordinate algebra of the double cover defined by a determinant. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.DeterminantRoot

variable {D : Type*} [CommRing D] [Algebra ℂ D] (a : D)

/-- The affine equation of the double cover is z² = a. -/
abbrev Ring := QuadraticAlgebra D a 0

def incl : D →ₐ[ℂ] Ring a := IsScalarTower.toAlgHom ℂ D (Ring a)

def z : Ring a := QuadraticAlgebra.omega

theorem z_sq : z a ^ 2 = incl a a := by
  rw [z, sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

theorem decompose (x : Ring a) : x = incl a x.re + incl a x.im * z a := by
  change x = algebraMap D (Ring a) x.re + algebraMap D (Ring a) x.im * QuadraticAlgebra.omega
  ext <;> simp

variable {S : Type*} [CommRing S] [Algebra ℂ S]

theorem hom_ext {f g : Ring a →ₐ[ℂ] S}
    (base : ∀ d, f (incl a d) = g (incl a d)) (root : f (z a) = g (z a)) : f = g := by
  apply AlgHom.ext
  intro x
  rw [decompose a x]
  simp only [map_add, map_mul, base, root]

/-- Extension of a homomorphism by prescribing a square root. -/
def lift (f : D →ₐ[ℂ] S) (u : S) (hu : u ^ 2 = f a) : Ring a →ₐ[ℂ] S where
  toFun x := f x.re + f x.im * u
  map_one' := by change f 1 + f 0 * u = 1; simp
  map_zero' := by change f 0 + f 0 * u = 0; simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_zero]
    rw [← hu]
    ring
  commutes' c := by
    change f (algebraMap ℂ D c) + f 0 * u = _
    rw [f.commutes, map_zero, zero_mul, add_zero]

@[simp] theorem lift_incl (f : D →ₐ[ℂ] S) (u : S) (hu : u ^ 2 = f a) (d : D) :
    lift a f u hu (incl a d) = f d := by
  change f d + f 0 * u = _
  simp

@[simp] theorem lift_z (f : D →ₐ[ℂ] S) (u : S) (hu : u ^ 2 = f a) :
    lift a f u hu (z a) = u := by
  change f 0 + f 1 * u = _
  simp

/-- Separation of the two coefficients follows by evaluating on the
two sheets over each point of the original group. -/
theorem separates (ha : IsUnit a) (hD : AlgebraicPointsSeparate D) :
    AlgebraicPointsSeparate (Ring a) := by
  intro x y h
  have both (p : D →ₐ[ℂ] ℂ) : p x.re = p y.re ∧ p x.im = p y.im := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p a) (n := 2) (by decide)
    have hne : u ≠ 0 := by
      intro he
      apply (ha.map p).ne_zero
      rw [← hu, he, zero_pow (by decide : 2 ≠ 0)]
    have hp := h (lift a p u hu)
    have hm := h (lift a p (-u) (by rw [neg_sq, hu]))
    change p x.re + p x.im * u = p y.re + p y.im * u at hp
    change p x.re + p x.im * -u = p y.re + p y.im * -u at hm
    constructor
    · linear_combination (hp + hm) / 2
    · apply mul_right_cancel₀ hne
      linear_combination (hp - hm) / 2
  exact QuadraticAlgebra.ext (hD _ _ (fun p ↦ (both p).1)) (hD _ _ (fun p ↦ (both p).2))

end ClassicalFPP.SectionSix.DeterminantRoot
