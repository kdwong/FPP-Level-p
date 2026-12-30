import SharedGK.Modules.Basic
import AlgebraicFPP.SymplecticIntegration
import AlgebraicFPP.Symplectic.SplitLevis
import ClassicalFPP.SectionFourOriginalDefiningPair
import ClassicalFPP.SectionFourOriginalCompactConnected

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

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFive
attribute [local instance] isKilling_sp
set_option maxHeartbeats 560000

variable {n : ℕ}

local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "𝔰" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ


open SectionFour

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_sp

/-- Every finite-dimensional representation of the complexification
of the split real symplectic Lie algebra restricts to an algebraic
representation of the original compact group. -/
theorem integratesFinite_split (r : ℕ) :
    IntegratesFinite (originalSymplecticCartanPair (r+1)) :=
  integratesFinite_symplectic (originalSymplecticCartanPair (r+1))
    (splitCompactRealization (r+1)) (compactOriginalCoordinate_connected (r+1))
    (symplecticComplexification (I := Fin (r+1)))
    (compactSymplecticDefiningRepresentation (r+1))
    (originalSymplecticDefiningAction_differential (r+1))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
