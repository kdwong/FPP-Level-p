import SharedGK.Modules.Basic
import AlgebraicFPP.TangentRestrictionFormula
import ClassicalFPP.RationalCompactGKModule

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv LieAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
namespace ClassicalFPP.CartanPair
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    (P : CartanPair A₀ g₀) (f : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₀))
    [AddCommGroup V] [Module ℂ V]

/-- The map of compact Lie algebras in the coordinates
of the larger group. -/
def compactDifferential :
    P.k →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B :=
  (coordinateTangentMap f).comp P.compactTangentEquiv.toLieHom

theorem compactDifferential_onto (h : Function.Surjective (coordinateTangentMap f)) :
    Function.Surjective (P.compactDifferential f) :=
  h.comp P.compactTangentEquiv.surjective

/-- The conjugation law in an arbitrary rational representation
restricted from a group with the same identity component. -/
theorem compactDifferential_conjugate
    (c : TauCeti.Comodule ℂ B V) (p : WithConv (B →ₐ[ℂ] ℂ)) (X Y : P.k)
    (h : conjugateTangent p (P.compactDifferential f X) = P.compactDifferential f Y)
    (v : V) :
    let d := corestrictRationalComodule f.toCoalgHom c
    P.compactRationalAction d Y (atPoint p.ofConv c v) =
      atPoint p.ofConv c (P.compactRationalAction d X v) := by
  letI := c
  let d := corestrictRationalComodule f.toCoalgHom c
  have he (Z : P.k) : P.compactRationalAction d Z =
      lieAction V (P.compactDifferential f Z) :=
    CompactFactor.restricted_differential f c (P.compactTangentEquiv Z)
  change P.compactRationalAction d Y _ = atPoint p.ofConv c (P.compactRationalAction d X v)
  rw [he,he,← h]
  exact lieAction_conjugate_atPoint c p (P.compactDifferential f X) v

end ClassicalFPP.CartanPair
