import AlgebraicFPP.CharacterIdealSplitting
import AlgebraicFPP.CentralReduction

/-! The central reduction theorem for a compact character of a linearly reductive group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket
variable (ζ : AlgebraicGroupLieAlgebra ℂ A → ℂ)
  (hζ : ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) D, ζ (conjugateTangent k D) = ζ D)
variable [FiniteDimensional ℂ g] (p : Submodule ℂ g)
  (hp : IsCompl p P.inclusion.range.toSubmodule)
  (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
  (hb : ∀ X u v : g, B ⁅X,u⁆ v = -B u ⁅X,v⁆)
  (hs : ∀ x y, B x y = B y x)
  (ho : ∀ Y ∈ p, ∀ X, B Y (P.inclusion X) = 0)
  (he : InvariantExtension P.inclusion p)

include hζ hp hB hb hs ho he in
/-- Suppose that every infinitesimally invariant polynomial on the
orthogonal complement extends to an adjoint invariant polynomial.
Then an operator commuting with the compact Lie algebra acts on a
vector of the given compact character as a central element.
Connectedness is unnecessary. -/
theorem central_modulo_character (hred : IsLinearlyReductive.{0} A) :
    CentralModuloCharacter P.inclusion ζ :=
  central_of_extension P.inclusion ζ p hp B hB hb hs ho he
    (character_ideal_splits (P := P) ζ hζ hred)

include hp hB hb hs ho he in
theorem central_modulo_trivial (hred : IsLinearlyReductive.{0} A) :
    CentralModuloCharacter P.inclusion (fun _ ↦ 0) :=
  central_modulo_character (P := P) (fun _ ↦ 0) (fun _ _ ↦ rfl)
    p hp B hB hb hs ho he hred

end ClassicalFPP.ABPTV
