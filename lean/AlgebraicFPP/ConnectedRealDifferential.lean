import AlgebraicFPP.ConnectedCoordinateDifferential
import AlgebraicFPP.ConnectedPairCover
import ClassicalFPP.CoordinateTangentConjugation

/-! A homomorphism of connected compact groups respects their real forms if its differential does. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Langlands.AlgebraicGeometry
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

theorem conjugation_derivation (δ : CoordinateConjugation B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (y : B) :
    D.val (δ.equiv y) = δ.equiv ((δ.tangent D).val y) :=
  (δ.involutive _).symm

theorem real_of_differential [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hB : AlgebraicPointsSeparate B) (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : A →ₐc[ℂ] B) (σ : CoordinateConjugation A) (δ : CoordinateConjugation B)
    (ht : ∀ D, coordinateTangentMap r (δ.tangent D) = σ.tangent (coordinateTangentMap r D))
    (x : A) : r (σ.equiv x) = δ.equiv (r x) := by
  apply sub_eq_zero.mp
  refine zero_of_invariant_derivations hB hb (fun y ↦ r (σ.equiv y) - δ.equiv (r y)) ?_ ?_ x
  · intro y
    rw [map_sub,CoalgHomClass.counit_comp_apply,σ.counit,δ.counit,
      CoalgHomClass.counit_comp_apply,sub_self]
  · intro D y
    refine ⟨(coordinateTangentMap r (δ.tangent D)).val y,?_⟩
    rw [map_sub,← coordinate_derivation,conjugation_derivation σ,conjugation_derivation δ,
      ← ht,← coordinate_derivation r (δ.tangent D) y]

open SectionFour SectionSeven
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [T : Q.Presentation]

/-- The compact homomorphism and the Lie algebra isomorphism
determine a covering as soon as the two infinitesimal squares commute
and the compact differential is onto. -/
theorem cover_of_differential [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]
    (ha : ∀ x : A, x*x = x → x = 0 ∨ x = 1)
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : A →ₐc[ℂ] B) (hr : Function.Surjective (coordinateTangentMap r))
    (j : h ≃ₗ⁅ℂ⁆ g) (Γ : PairConjugation P) (γ : PairConjugation Q)
    (hc : ∀ z, j (γ.lie z) = Γ.lie (j z))
    (he : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap r D)) :
    ∃ F : PairCover Γ γ, F.coordinates = r ∧ F.lie = j := by
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap T.injective
  have hi := injective_of_surjective_differential R.separates ha r hr
  have had := pairCoordinate_adjoint_of_connected P Q r j.toLieHom T.separates hb
    R.adjoint_differential T.adjoint_differential he
  refine ⟨⟨r,hi,T.separates,j,he,had,hc,?_⟩,rfl,rfl⟩
  apply real_of_differential T.separates hb
  intro D
  apply R.injective
  rw [← he,← γ.inclusion,hc,he,Γ.inclusion]

end ClassicalFPP.CompactFactor
