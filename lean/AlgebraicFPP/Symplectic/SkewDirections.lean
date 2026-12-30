import ClassicalFPP.RationalHermitianDifferential
import SharedGK.CharacterTwists.Characters
import AlgebraicFPP.Symplectic.HermitianInduction

/-! Infinitesimal invariance of pairings between two character twists. -/
noncomputable section
open TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] (Γ : PairConjugation P)
    (Z : Representations.{0} P) (χ ψ : PairCharacter P)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)

/-- The directions along which two twisted actions are skew adjoint to
one another, after conjugation in the first argument. -/
def skewDirections : Submodule ℂ g where
  carrier := {X | ∀ v w, b ((pairCharacterTwist ψ Z).action (Γ.lie X) v) w +
    b v ((pairCharacterTwist χ Z).action X w) = 0}
  zero_mem' := by
    intro v w
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  add_mem' := by
    intro X Y hX hY v w
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, hX v w, hY v w, add_zero]
  smul_mem' := by
    intro a X hX v w
    simp only [map_smulₛₗ, map_smul, LinearMap.smul_apply, starRingEnd_apply, RingHom.id_apply, star_star,
      smul_eq_mul]
    rw [← mul_add, hX v w, mul_zero]

theorem trivialCompactTwist_action (hχ : (χ.value : B) = 1)
    (D : AlgebraicGroupLieAlgebra ℂ B) (v : Z.V) :
    (pairCharacterTwist χ Z).action (P.inclusion D) v = Z.action (P.inclusion D) v := by
  have ht : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  rw [pairCharacterTwist_action, χ.tangent, hχ, ht, zero_smul, add_zero]

/-- Invariance under the compact algebraic group implies infinitesimal
invariance on the compact tangent Lie algebra for both twists. -/
theorem compact_mem_skewDirections (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hi : ∀ u : WithConv (B →ₐ[ℂ] ℂ), ∀ x y,
      b (atPoint (Γ.coordinate.point u).ofConv Z.coaction x)
        (atPoint u.ofConv Z.coaction y) = b x y)
    (D : AlgebraicGroupLieAlgebra ℂ B) : P.inclusion D ∈ skewDirections Γ Z χ ψ b := by
  intro v w
  rw [Γ.inclusion, trivialCompactTwist_action Z ψ hψ, trivialCompactTwist_action Z χ hχ,
    Z.differential, Z.differential]
  exact sesquilinear_differential_of_invariant Γ.coordinate
    (inferInstance : P.Presentation).separates Z.coaction b hi D v w

end ClassicalFPP.CompactMultiplicity
