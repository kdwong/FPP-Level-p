import SharedGK.Modules.Basic
import AlgebraicFPP.CommonDiagonalTangent
import ClassicalFPP.SectionSevenSpinTorus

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


open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

open SectionSeven
local notation "U" => DiagonalLaurentCoordinate (I ⊕ Unit)

def spinDirections {V : Type} [AddCommGroup V] [Module ℂ V] (b : I → V) (o : I) :
    (I ⊕ Unit) → V :=
  Sum.elim (fun i ↦ b i - b o) (fun _ ↦ (2 : ℂ) • b o)

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} (D : CompactWeightData P) (b : Module.Basis I ℂ D.h)

/-- The common half turn is obtained by composing with the homomorphism
of Laurent tori associated to the even-sum lattice. -/
def spin_of_directions (o : I) (s : (ℂ ⊗[ℝ] A) →ₐc[ℂ] U)
    (hs : ∀ k, coordinateTangentMap s (diagonalLaurentTangent k) =
      P.compactTangentEquiv (spinDirections (V := D.h) b o k).val) : SpinTorus D b where
  restrict := doubleDiagonal.comp s
  z := (halfTurn o).comp (doubleDiagonal.comp s).toAlgHom
  full_rotation i := AlgHom.ext fun x ↦ halfTurn_double_eq i o (s x)
  tangent i := by
    rw [coordinateTangentMap_comp,LieHom.comp_apply,double_tangent,map_add,map_smul,hs,hs]
    change (2 : ℂ) • P.compactTangentEquiv ((b i).val - (b o).val) +
      P.compactTangentEquiv ((2 : ℂ) • (b o).val) = _
    rw [map_smul,map_sub,smul_sub,sub_add_cancel]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
