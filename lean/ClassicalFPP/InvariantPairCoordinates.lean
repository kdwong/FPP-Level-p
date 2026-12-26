import SharedGK.PairData
import ClassicalFPP.RationalPointSeparation

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def invariantSubalgebraPair {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] (P : PairCoordinates A g) (S : LieSubalgebra ℂ g)
    (hA : AlgebraicPointsSeparate A) (hinc : ∀ D, P.inclusion D ∈ S)
    (hS : ∀ p x, x ∈ S → atPoint p P.adjoint x ∈ S) : PairCoordinates A S where
  inclusion :=
    { toFun D := ⟨P.inclusion D, hinc D⟩
      map_add' D E := Subtype.ext (P.inclusion.map_add D E)
      map_smul' a D := Subtype.ext (P.inclusion.map_smul a D)
      map_lie' := Subtype.ext (P.inclusion.map_lie _ _) }
  adjoint :=
    letI := P.adjoint
    (subcomoduleOfAlgebraicPoints hA P.adjoint S.toSubmodule hS).instComodule

theorem invariantSubalgebraPair_adjoint {A g : Type*}
    [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : PairCoordinates A g) (S : LieSubalgebra ℂ g)
    (hA : AlgebraicPointsSeparate A) (hinc : ∀ D, P.inclusion D ∈ S)
    (hS : ∀ p x, x ∈ S → atPoint p P.adjoint x ∈ S) :
    (S.incl.toLinearMap.rTensor A).comp
      (invariantSubalgebraPair P S hA hinc hS).adjoint.coact =
      P.adjoint.coact.comp S.incl.toLinearMap :=
  letI := P.adjoint
  (subcomoduleOfAlgebraicPoints hA P.adjoint S.toSubmodule hS).subtype.map_coact

end ClassicalFPP.SectionFour
