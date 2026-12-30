import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralCartanAxes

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
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]

/-- A full Cartan may be expressed in any complex Lie coordinates.
Integrality on the weight lattice gives a compact algebraic torus
with the prescribed differential. -/
theorem torus_of_integral_coordinates :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    ∀ (E : (𝔤) ≃ₗ⁅ℂ⁆ L) (Y : I → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
      (C : PositiveCartan L) (X : I → C.h),
    (∀ i, E (P.inclusion (Y i)) = (X i).val) →
    (∀ i, IntegralAxis C.h C.positiveElement (X i)) →
    ∃ s : (ℂ ⊗[ℝ] A) →ₐc[ℂ] DiagonalLaurentCoordinate I,
      ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) = Y i := by
  letI := H.simple
  intro P h E Y C X he hx
  obtain ⟨r,hr,_,ht,_⟩ := h
  apply restrict_to_torus (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r)
    (restriction_surjective r hr.1) Y
  intro V _ _ _ _
  let d := (lieAction (B := ℂ ⊗[ℝ] G) V).comp complex_tangent
  let ρ := d.comp E.symm.toLieHom
  letI : LieRingModule L V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ L V := LieModule.compLieHom V ρ
  have hi (i : I) : P.inclusion (Y i) = E.symm (X i).val :=
    (E.symm_apply_apply _).symm.trans (congrArg E.symm (he i))
  simp only [tangent_restriction P r ht,hi]
  exact integral_weights_span (V := V) C.h C.positiveElement X hx

end InvariantDifferentials
end ABPTV
end ClassicalFPP
