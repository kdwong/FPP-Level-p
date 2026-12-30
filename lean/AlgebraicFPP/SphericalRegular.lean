import ClassicalFPP.SectionTenRegularForm
import ClassicalFPP.CompactAlgebraicCoordinateFunctional

/-! The regular functions on the compact group. -/
noncomputable section
open WithConv
open scoped ComplexConjugate
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
open ABPTV SectionTen RationalComodule

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ B B)

/-- A left-invariant regular function is constant. -/
theorem constant_of_left_invariant (hB : AlgebraicPointsSeparate B)
    (x : B) (h : ∀ k : Points B, leftTranslate k x = x) :
    x = (1 : Points B).ofConv x • (1 : B) := by
  apply hB
  intro p
  have he := leftTranslate_eval (toConv p) 1 x
  rw [h,mul_one] at he
  rw [map_smul,map_one,smul_eq_mul,mul_one]
  exact he.symm

/-- The action of a real point on the right preserves the Hermitian
pairing of the regular representation. -/
theorem regular_right_invariant (hB : AlgebraicPointsSeparate B)
    (γ : CoordinateConjugation B) (y : B →ₗ[ℂ] ℂ)
    (p : Points B) (hp : γ.point p = p)
    (hy : ∀ z, y (atPoint p.ofConv (reg) z) = y z) (x z : B) :
    regularForm γ y (atPoint p.ofConv (reg) x) (atPoint p.ofConv (reg) z) =
      regularForm γ y x z := by
  have h (q : Points B) (a : B) : q.ofConv (γ.equiv a) = conj ((γ.point q).ofConv a) := by
    rw [CoordinateConjugation.point_apply,Complex.conj_conj]
  have e : γ.equiv (atPoint p.ofConv (reg) x) * atPoint p.ofConv (reg) z =
      atPoint p.ofConv (reg) (γ.equiv x * z) := by
    apply hB
    intro t
    change (toConv t).ofConv _ = (toConv t).ofConv _
    rw [map_mul,h,regular_eval_atPoint,regular_eval_atPoint,regular_eval_atPoint,
      map_mul,h,γ.point_mul,hp]
  change y (γ.equiv (atPoint p.ofConv (reg) x) * atPoint p.ofConv (reg) z) =
    y (γ.equiv x * z)
  rw [e,hy]

/-- Left translation by a compact real point preserves the same pairing. -/
theorem regular_left_invariant (hB : AlgebraicPointsSeparate B)
    (γ : CoordinateConjugation B) (y : B →ₗ[ℂ] ℂ)
    (p : Points B) (hp : γ.point p = p)
    (hy : ∀ q : Points B, ∀ a, y (leftTranslate q a) = y a) (x z : B) :
    regularForm γ y (leftTranslate p x) (leftTranslate p z) = regularForm γ y x z := by
  change y (γ.equiv (leftTranslate p x) * leftTranslate p z) = y (γ.equiv x * z)
  rw [conjugate_translate hB, hp, ← translate_product hB, hy]

end ClassicalFPP.SectionNine
