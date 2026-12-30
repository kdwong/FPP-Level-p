import AlgebraicFPP.TranslatedDifferential
import ClassicalFPP.ConnectedLieSubspaces
import AlgebraicFPP.HCObject

/-! Simplicity under a scalar translation of the differentiated representation. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}

/-- On a connected compact pair, adding a scalar Lie character to a
simple module preserves simplicity for the Lie algebra. -/
theorem simple_shifted_of_connected
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1) (hZ : Z.IsIrreducible)
    (ℓ : g →ₗ⁅ℂ⁆ ℂ) (N : Submodule ℂ Z.V)
    (hn : ∀ X y, y ∈ N → CompactFactor.shiftedAction Z.action ℓ X y ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI : LieRingModule g Z.V := LieRingModule.compLieHom Z.V Z.action
  letI : LieModule ℂ g Z.V := LieModule.compLieHom Z.V Z.action
  letI : LieModule.IsIrreducible ℂ g Z.V := Z.lieIrreducible_of_connected R.separates hc hZ
  let T : LieSubmodule ℂ g Z.V := { N with
    lie_mem := by
      intro X y hy
      have h : Z.action X y + ℓ X • y ∈ N := hn X y hy
      exact (N.add_mem_iff_left (N.smul_mem (ℓ X) hy)).mp h }
  rcases IsSimpleOrder.eq_bot_or_eq_top T with ht | ht
  · exact .inl (congrArg LieSubmodule.toSubmodule ht)
  exact .inr (congrArg LieSubmodule.toSubmodule ht)

end Representations

end ClassicalFPP
