import AlgebraicFPP.CharacterDifferential

/-! The effect of an invariant linear summand on the parabolic
correction for a compact character. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : A →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)


variable {ι : Type} [Fintype ι]

/-- Suppose a linear form is invariant under the compact subgroup used
in the integral, and agrees with the character differential on the
chosen tangent directions. Adding this form to both parabolic
exponents preserves the correction identity. -/
theorem linear_correction (q : LieSubalgebra ℂ g) (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (ψ : Module.Dual ℂ g)
    (hi : ∀ (p : B →ₐ[ℂ] ℂ) (Z : q), ψ (R.pair.adjoint (κ p) Z.val) = ψ Z.val)
    (hw : ∀ j, F.weight (coordinateTangentMap u (D j)) =
      ψ (P.inclusion (coordinateTangentMap u (D j))))
    (p : B →ₐ[ℂ] ℂ) (Z U : q) (β : ι → B)
    (hU : R.pair.adjoint (κ p) Z.val =
      U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (D j)))
    (a b : ℂ) (v w : B) (h : a = p (b • (1 : B) + v + w)) :
    a + ψ U.val + ∑ j, p (β j) * F.weight (coordinateTangentMap u (D j)) =
      p ((b + ψ Z.val) • (1 : B) + v + w) := by
  have he := hi p Z
  rw [hU,map_add,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  simp only [hw,← add_assoc]
  rw [add_assoc a,he,h]
  simp only [map_add,map_smul,map_one,smul_eq_mul,mul_one]
  ring

end CharacterCoefficient
end ClassicalFPP.ABPTV
