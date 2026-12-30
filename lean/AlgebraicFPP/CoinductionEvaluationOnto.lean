import AlgebraicFPP.ParabolicLieCounit
import ClassicalFPP.RationalCoinducedFiniteSupport

/-! Surjectivity of evaluation on the normalized parabolic coefficient. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace RationalCoinduction
open Representations RationalComodule

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {p l m : LieSubalgebra ℂ g}
  {T : GKCoordinates B g} [R : T.Presentation]
  {Q : GKCoordinates B p} [S : Q.Presentation]
  {L : GKCoordinates B l} [D : L.Presentation]

/-- For a coefficient inflated from a Levi on a connected compact
group, evaluation at the enveloping unit is onto. -/
theorem inducingEvaluation_onto [FiniteDimensional ℂ g]
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (hi : p.incl.comp Q.inclusion = T.inclusion)
    (hi' : l.incl.comp L.inclusion = T.inclusion)
    (hd : IsCompl p.toSubmodule m.toSubmodule)
    (r : p →ₗ⁅ℂ⁆ l) (h : l ≤ p)
    (hr : ∀ x : l, r (LieSubalgebra.inclusion h x) = x)
    (hn : ∀ (x : l) (y : m), ⁅(x : g), (y : g)⁆ ∈ m)
    (Z : Representations.{0} Q)
    (hf : ∀ x, Z.action (LieSubalgebra.inclusion h (r x)) = Z.action x) :
    Function.Surjective (inducingEvaluation p Z R.preservesBracket) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective T.inclusion.toLinearMap R.injective
  obtain ⟨X,f,hf',hs⟩ :=
    exists_parabolic_surjection hc hi hi' hd r h hr hn Z hf
  obtain ⟨F,⟨_,he⟩,_⟩ := (evaluation_isCounit p Z R.preservesBracket).2 X f hf'
  intro z
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨F x,LinearMap.congr_fun he x⟩

end RationalCoinduction

end ClassicalFPP
