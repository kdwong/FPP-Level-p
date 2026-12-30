import ClassicalFPP.SectionSixOriginalLeviProduct
import AlgebraicFPP.Symplectic.LieCoordinates

/-! The original rational Levi module in the proved product Lie coordinates. -/

noncomputable section
open Matrix Module TauCeti.Comodule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [LieAlgebra.IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

local notation "L" => (ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) × SignaturePositiveMatrixLie I K a b
local notation "e" => signatureOriginalLeviProductEquiv I K E F Q a b ha hb hgrading

/-- The original compact Levi and its full adjoint coaction are retained;
only the Lie coordinates are changed by the established equivalence. -/
abbrev signatureOriginalLeviProductPair : GKCoordinates B L :=
  inLieCoordinates Q.leviPair (e)

def signatureOriginalLeviProductModule (Z : Representations.{u} Q.leviPair) :
    Representations.{u} (signatureOriginalLeviProductPair E I F K Q a b ha hb hgrading) :=
  inLieCoordinateModule Q.leviPair (e) Z

theorem signatureOriginalLeviProductModule_action (Z : Representations.{u} Q.leviPair)
    (X : L) (z : Z.V) :
    (signatureOriginalLeviProductModule E I F K Q a b ha hb hgrading Z).action X z =
      Z.action (e X) z := rfl

theorem signatureOriginalLeviProductModule_irreducible (Z : Representations.{u} Q.leviPair)
    (hZ : Z.IsIrreducible) :
    (signatureOriginalLeviProductModule E I F K Q a b ha hb hgrading Z).IsIrreducible :=
  inLieCoordinateModule_simple Q.leviPair (e) Z hZ

end ClassicalFPP.SectionSix
