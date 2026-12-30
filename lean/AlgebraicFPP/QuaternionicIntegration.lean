import SharedGK.Modules.Basic
import AlgebraicFPP.SymplecticIntegrationCoordinates
import AlgebraicFPP.Symplectic.QuaternionicLevis
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SectionFiveQuaternionicProductConnected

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


open SectionFour SectionSix
private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)

private theorem quaternionic_defining_tangent (p q : ℕ) :
    letI := quaternionicCompactProductDefining p q
    ∀ D, minusculeDefiningLieHom
      (quaternionicSymplecticComplexification _ (signaturePlaneSign_square (Fin p) (Fin q))
        (quaternionicCompactOriginalTangentInclusion p q D)) =
      lieAction ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) → ℂ) D := by
  letI := quaternionicCompactProductDefining p q
  intro D
  have h := (quaternionicCompactProductDefining_differential p q D).symm.trans
    (rationalDefiningDifferentialMatrix_eq (quaternionicCompactProductDefining p q) D)
  exact (congrArg Matrix.toLin' h).trans (Matrix.toLin'_toMatrix' _)

/-- The two compact factors integrate every finite-dimensional
module of the quaternionic symplectic Lie algebra. -/
theorem integratesFinite_quaternionic (p q : ℕ) (hn : 0 < p + q) :
    IntegratesFinite (originalQuaternionicSymplecticCartanPair p q) := by
  letI : Nonempty (Fin p ⊕ Fin q) := Fintype.card_pos_iff.mp (by simpa using hn)
  exact integratesFinite_symplectic_indices (originalQuaternionicSymplecticCartanPair p q)
    (quaternionicProductRealization p q) (quaternionicCompactProductCoordinate_connected p q)
    (quaternionicSymplecticComplexification _ (signaturePlaneSign_square (Fin p) (Fin q)))
    (quaternionicCompactProductDefining p q) (quaternionic_defining_tangent p q)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
