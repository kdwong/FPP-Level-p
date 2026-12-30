import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenLaurentParity
import ClassicalFPP.DiagonalLaurentFrontRestriction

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

/-- In the basis formed by the coordinate differences and a doubled
last direction, all exponents of a character have the same parity. -/
def doubledRow : ((I ⊕ Unit) → ℤ) →+ (I → ℤ) where
  toFun m i := 2 * m (.inl i) + m (.inr ())
  map_zero' := by ext; simp
  map_add' x y := by
    ext
    simp only [Pi.add_apply]
    ring

def doubleDiagonal : U →ₐc[ℂ] T :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ doubledRow

theorem double_monomial (m : (I ⊕ Unit) → ℤ) :
    doubleDiagonal (diagonalLaurentMonomial m) = diagonalLaurentMonomial (doubledRow m) := by
  simp [doubleDiagonal,diagonalLaurentMonomial]

theorem halfTurn_double (i : I) (m : (I ⊕ Unit) → ℤ) :
    halfTurn i (doubleDiagonal (diagonalLaurentMonomial m)) =
      (-1 : ℂ) ^ m (.inr ()) := by
  rw [double_monomial,halfTurn_monomial]
  change (-1 : ℂ) ^ (2 * m (.inl i) + m (.inr ())) = _
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),zpow_mul]
  norm_num

theorem halfTurn_double_eq (i j : I) (x : U) :
    halfTurn i (doubleDiagonal x) = halfTurn j (doubleDiagonal x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single m z =>
    have he : (AddMonoidAlgebra.single m z : U) = z • diagonalLaurentMonomial m := by
      simp [diagonalLaurentMonomial,AddMonoidAlgebra.smul_single]
    rw [he,map_smul,map_smul,map_smul,halfTurn_double,halfTurn_double]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
