import ClassicalFPP.SectionSevenTwists
import ClassicalFPP.CartanPairConnectedIntertwiners

/-! Equivariance of the Cartan involution and simplicity of a twisted module. -/

noncomputable section
open Langlands.HarishChandra
open Representation Module CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

local notation "B" => ℂ ⊗[ℝ] A
local notation "θ" => complexificationLieEquiv P.theta

/-- On a connected compact group the Cartan involution intertwines
the adjoint representation. Its differential fixes the compact algebra. -/
theorem cartanEquivariant_of_connected
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1) : CartanEquivariant P := by
  letI := P.adjoint
  apply P.colinear_of_compactTangentIntertwining ρP.separates hc (θ).toLieHom.toLinearMap
  intro D v
  rw [RationalComodule.lieAction_apply, RationalComodule.lieAction_apply,
    P.adjoint_differential, P.adjoint_differential]
  change (θ) ⁅P.inclusion D, v⁆ = ⁅P.inclusion D, (θ) v⁆
  have he : (θ) (P.inclusion D) = P.inclusion D := cartan_fixes_inclusion P D
  rw [LieEquiv.map_lie, he]

/-- Precomposition by the Cartan involution preserves simplicity,
since the compact coaction is unchanged and the involution is surjective. -/
theorem twisted_irreducible (h : CartanEquivariant P)
    (X : Representations.{0} P.pairCoordinates) (hx : X.IsIrreducible) :
    (twisted h X).IsIrreducible := by
  unfold Representations.IsIrreducible twisted
  rw [inflate_coaction]
  refine ⟨hx.1, fun S hs ↦ hx.2 S ?_⟩
  intro Y v hv
  obtain ⟨Z, rfl⟩ := (θ).surjective Y
  exact hs Z v hv

end ClassicalFPP.SectionSeven
