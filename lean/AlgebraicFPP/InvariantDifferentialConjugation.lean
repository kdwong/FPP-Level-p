import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedCoordinateDifferential
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.ComplexCoordinateConjugation

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open CompactFactor Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A}
  {a x : A} {b y : B}

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hb : AlgebraicPointsSeparate B) (hc : ∀ e : B, e*e = e → e = 0 ∨ e = 1)

private theorem differential_conjugate (γ : CoordinateConjugation A)
    (D : AlgebraicGroupLieAlgebra ℂ A) (a : A) :
    D.val (γ.equiv a) = γ.equiv ((γ.tangent D).val a) :=
  (γ.involutive (D.val (γ.equiv a))).symm

include hb hc in
/-- A morphism from a connected group is defined over the reals if
its differential is defined over the reals. -/
theorem conjugation_map (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
    (r : A →ₐc[ℂ] B)
    (h : ∀ D, coordinateTangentMap r (δ.tangent D) = γ.tangent (coordinateTangentMap r D))
    (a : A) : δ.equiv (r a) = r (γ.equiv a) := by
  let f : A → B := fun x ↦ δ.equiv (r x) - r (γ.equiv x)
  apply sub_eq_zero.mp
  change f a = 0
  apply zero_of_invariant_derivations hb hc f _ _ a
  · intro x
    dsimp only [f]
    rw [map_sub,δ.counit,CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply,γ.counit,sub_self]
  · intro D x
    refine ⟨(coordinateTangentMap r (δ.tangent D)).val x,?_⟩
    dsimp only [f]
    rw [map_sub,differential_conjugate,← coordinate_derivation,← coordinate_derivation,
      differential_conjugate γ,h]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
