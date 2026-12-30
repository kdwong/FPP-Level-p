import SharedGK.Modules.Basic
import ClassicalFPP.RationalConnectedIntertwiners

/-! Compact equivariance of central operators for a connected compact group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule TauCeti.Comodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] (X : Representations.{0} P)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.action

/-- Connectedness suffices, even if the Lie algebra contains a central summand. -/
theorem compact_central_commute
    (hK : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (z : Subalgebra.center ℂ (U)) (k : R.K) (v : X.V) :
    X.compactAction k (ρ z.val v) = ρ z.val (X.compactAction k v) := by
  letI := X.coaction
  have hd (D : AlgebraicGroupLieAlgebra ℂ A) (w : X.V) :
      ρ z.val (lieAction (B := A) X.V D w) = lieAction (B := A) X.V D (ρ z.val w) := by
    have he := congrArg (ρ) (Subalgebra.mem_center_iff.mp z.property
      (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion D)))
    rw [map_mul,map_mul,UniversalEnvelopingAlgebra.lift_ι_apply,X.differential] at he
    exact DFunLike.congr_fun he.symm w
  have hu := colinear_of_lieIntertwining_of_connected R.separates hK (ρ z.val) hd
  rw [← X.action_coaction,R.action_apply,R.action_apply]
  exact atPoint_natural (R.point k) (ρ z.val) hu v

end ClassicalFPP.ABPTV
