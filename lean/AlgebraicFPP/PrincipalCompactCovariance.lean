import SharedGK.Modules.Basic
import AlgebraicFPP.RealOneParameterAction
import ClassicalFPP.FiniteCoefficientAdjoint
import AlgebraicFPP.PrincipalCentralSpin

/-! Covariance of a compact tangent vector scaled by the stabilizer. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule TauCeti.Comodule WithConv
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
open Langlands.LinearAlgebraicGroups CompactFactor

theorem tangent_scaled (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (r : ℂ)
    (h : atPoint p P.adjoint (P.inclusion D) = r • P.inclusion D)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (x : V) :
    atPoint p a (infinitesimal a D x) = r • infinitesimal a D (atPoint p a x) := by
  have he : conjugateTangent (toConv p) D = r • D := by
    apply P.injective_inclusion
    rw [map_smul]
    exact (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g)) (toConv p) D).symm.trans h
  let := a
  have hx := lieAction_conjugateTangent_apply a (toConv p) D x
  dsimp only at hx
  rw [he,map_smul] at hx
  exact hx.symm

#print axioms tangent_scaled
end ClassicalFPP.SectionSeven
