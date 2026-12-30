import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourZeroLeviHarishChandra
import ClassicalFPP.SectionFourZeroGradePair

/-! Harish--Chandra transport for an actual restricted grading equal to zero. -/

noncomputable section
open Langlands.HarishChandra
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

section Coordinates

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] (U : GKCoordinates A g₁) [U.Presentation]
  (W : GKCoordinates B g₂) [R : W.Presentation]
  (φ : A →ₐc[ℂ] B) (j : g₂ →ₗ⁅ℂ⁆ g₁)
  (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D))
  (ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z))
  (hp : AlgebraicPointsSeparate B) (Z : Representations.{0} U)

local notation "T" => pairCoordinateTransport U W φ j hi ha hp Z
variable (ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra)

abbrev TransportedAction.Compact : Prop :=
  (ABPTV.inCoordinates (P := W) R
    ⟨(T), (T).isHC_iff.mpr ht⟩).coaction = corestrictRationalComodule φ.toCoalgHom Z.coaction

abbrev TransportedAction.Lie : Prop :=
  (⟨(T), (T).isHC_iff.mpr ht⟩ : HC.{0} R.pair).obj.lieAction = Z.action.comp j

private theorem transported_compact : TransportedAction.Compact U W φ j hi ha hp Z ht :=
  pairCoordinateTransport_coaction U W φ j hi ha hp Z

private theorem transported_lie : TransportedAction.Lie U W φ j hi ha hp Z ht :=
  pairCoordinateTransport_action U W φ j hi ha hp Z

end Coordinates

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable {n : ℕ} (c : Fin n → ℝ) (hc : c = 0)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
local notation "L" => originalGradedLeviPair n c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

theorem zeroGradeModule_harishChandra (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    (zeroGradeModule c hc Y).IsHarishChandra :=
  pairCoordinateTransport_harishChandra (L) (P) (zeroGradeCoordinateEquiv c hc)
    (zeroGradeLieEquiv c hc) (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y hY

/-- The actual zero factor as a Harish--Chandra module on its unchanged vector space. -/
abbrev zeroGradeObject (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    HC.{0} (splitSymplecticPresentation n).pair :=
  ⟨zeroGradeModule c hc Y,
    (zeroGradeModule c hc Y).isHC_iff.mpr (zeroGradeModule_harishChandra c hc Y hY)⟩

theorem zeroGradeObject_irreducible (Y : Representations.{0} (L))
    (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    (ABPTV.inCoordinates («P» := (P)) (splitSymplecticPresentation n)
      (zeroGradeObject c hc Y hY)).IsIrreducible :=
  zeroGradeModule_irreducible c hc Y hI

theorem zeroGradeObject_compactAction (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    TransportedAction.Compact (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y
    (zeroGradeModule_harishChandra c hc Y hY) :=
  transported_compact (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y
    (zeroGradeModule_harishChandra c hc Y hY)

theorem zeroGradeObject_lieAction (Y : Representations.{0} (L)) (hY : Y.IsHarishChandra) :
    TransportedAction.Lie (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y
    (zeroGradeModule_harishChandra c hc Y hY) :=
  transported_lie (L) (P) (zeroGradeCoordinateEquiv c hc).toBialgHom
    (zeroGradeLieEquiv c hc).toLieHom (zeroGradePair_inclusion c hc)
    (zeroGradePair_adjoint c hc) (compactCoordinateAlgebraicPointsSeparate n) Y
    (zeroGradeModule_harishChandra c hc Y hY)

end ClassicalFPP.SectionFour
