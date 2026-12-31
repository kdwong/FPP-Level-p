import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneStringParity

/-! Differential of the simultaneous rotation in the two restrictions. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)

  (N : NormalizedData P.pairCoordinates M)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P₀" => N.parabolicData

/-- The same doubled angle acts on the compact source and on the fibre.
No identification of the two compact actions is required. -/
theorem plane_tangent (Y : P.k) (u : AlgebraicGroupLieAlgebra ℂ B)
    (hu : (P₀).ambientPair.inclusion u = (2 : ℂ) • Y.val) :
    (tangentFunctional B u).comp (P₀).compact.coordinate.toCoalgHom.toLinearMap =
      (2 : ℂ) • tangentFunctional _ (P.compactTangentEquiv Y) := by
  have he : (P₀).compact.tangent u = (2 : ℂ) • P.compactTangentEquiv Y := by
    apply P.injective_inclusion
    rw [map_smul,P.compactTangentEquiv_inclusion]
    exact (DFunLike.congr_fun (P₀).compact.inclusion_eq.symm u).trans hu
  rw [(P₀).compact.tangent_eq, he]
  apply LinearMap.ext
  intro b
  exact map_smul (Coalgebra.counit : (ℂ ⊗[ℝ] A) →ₗ[ℂ] ℂ) (2 : ℂ) ((P.compactTangentEquiv Y).val b)

theorem plane_tangent_action (H : PositiveCartan (ℂ ⊗[ℝ] g)) (hh : H.h ≤ (P₀).parabolic)
    (k : H.h) (u : AlgebraicGroupLieAlgebra ℂ B)
    (hu : (P₀).ambientPair.inclusion u = k.val) :
    rowAction Z.coaction (tangentFunctional B u) =
      Z.action ((P₀).projection (LieSubalgebra.inclusion hh k)) := by
  have he : (P₀).parabolicPair.inclusion u = LieSubalgebra.inclusion hh k :=
    Subtype.ext ((DFunLike.congr_fun (P₀).parabolic_inclusion u).trans hu)
  have ht : (P₀).projection ((P₀).parabolicPair.inclusion u) = M.inclusion u :=
    DFunLike.congr_fun (P₀).projection_inclusion u
  rw [← he,ht]
  exact (Z.differential u).symm

#print axioms plane_tangent
#print axioms plane_tangent_action
end ClassicalFPP.SectionSeven
