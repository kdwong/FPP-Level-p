import ClassicalFPP.SectionFourZeroLeviPair
import ClassicalFPP.SectionFourPairCoordinateHarishChandra

/-! Harish--Chandra finiteness for the actual residual symplectic module. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

def harishChandraOfCoordinateTransport
    {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [IsSemisimple ℝ g₀] (P : CartanPair A g₀)
    (Q : PairCoordinates B l) (φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] A))
    (j : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ l)
    (hinc : ∀ D, j (P.inclusion D) = Q.inclusion (coordinateTangentMap φ D))
    (hadj : ∀ k x, j (atPoint k P.adjoint x) =
      atPoint (k.comp φ.toAlgHom) Q.adjoint (j x))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (Y : GKModule.{0} Q)
    (hY : (pairCoordinateTransport Q P.pairCoordinates φ j hinc hadj hA Y).IsHarishChandra) :
    {X : HarishChandraAction P Y.V //
      (pairCoordinateTransport Q P.pairCoordinates φ j hinc hadj hA Y).IsIrreducible →
        X.IsIrreducible} :=
  let M := pairCoordinateTransport Q P.pairCoordinates φ j hinc hadj hA Y
  ⟨⟨M.coaction, M.action, hY⟩, fun hI ↦ hI⟩

section Projections

variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] (P : CartanPair A g₀)
  (Q : PairCoordinates B l) (φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] A))
  (j : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ l)
  (hinc : ∀ D, j (P.inclusion D) = Q.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ k x, j (atPoint k P.adjoint x) =
    atPoint (k.comp φ.toAlgHom) Q.adjoint (j x))
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (Y : GKModule.{0} Q)
  (hY : (pairCoordinateTransport Q P.pairCoordinates φ j hinc hadj hA Y).IsHarishChandra)

theorem harishChandraOfCoordinateTransport_compactAction :
    (harishChandraOfCoordinateTransport P Q φ j hinc hadj hA Y hY).val.compactAction =
      corestrictRationalComodule φ.toCoalgHom Y.coaction := rfl

theorem harishChandraOfCoordinateTransport_lieAction :
    (harishChandraOfCoordinateTransport P Q φ j hinc hadj hA Y hY).val.lieAction =
      Y.action.comp j := rfl

end Projections

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "L" => originalGradedLeviPair n (0 : Fin n → ℝ)

/-- The Harish--Chandra property of the given residual factor holds on
the original lower-rank symplectic pair. -/
theorem originalZeroLeviModule_harishChandra
    (Y : GKModule.{0} (L)) (hY : Y.IsHarishChandra) :
    (originalZeroLeviModule n Y).IsHarishChandra :=
  pairCoordinateTransport_harishChandra (L) (P)
    (compactConstantLevelOriginalEquiv n 0).symm (originalZeroLeviLieEquiv n).symm
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y hY

/-- The actual residual factor as a Harish--Chandra module for the
original symplectic group; both actions are those already transported. -/
def originalZeroLeviHarishChandraAction (Y : GKModule.{0} (L)) (hY : Y.IsHarishChandra) :
    HarishChandraAction (originalSymplecticCartanPair n) Y.V :=
  (harishChandraOfCoordinateTransport (originalSymplecticCartanPair n) (L)
    (compactConstantLevelOriginalEquiv n 0).symm.toBialgHom
    (originalZeroLeviLieEquiv n).symm.toLieHom
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y
      (originalZeroLeviModule_harishChandra n Y hY)).val

/-- Irreducibility concerns the very same residual representation. -/
theorem originalZeroLeviHarishChandraAction_irreducible
    (Y : GKModule.{0} (L)) (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    (originalZeroLeviHarishChandraAction n Y hY).IsIrreducible :=
  (harishChandraOfCoordinateTransport (originalSymplecticCartanPair n) (L)
    (compactConstantLevelOriginalEquiv n 0).symm.toBialgHom
    (originalZeroLeviLieEquiv n).symm.toLieHom
    (originalZeroLeviPair_inverse_inclusion n) (originalZeroLeviPair_inverse_adjoint n)
    (compactCoordinateAlgebraicPointsSeparate n) Y
      (originalZeroLeviModule_harishChandra n Y hY)).property
        (originalZeroLeviModule_irreducible n Y hI)

end ClassicalFPP.SectionFour
