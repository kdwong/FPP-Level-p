import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.LowestInCoordinates

/-! Preservation of a specified lowest compact type under a change of coordinates. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
open private compact_predicate_of_transport from AlgebraicFPP.Symplectic.LowestInCoordinates

section CompactTransport

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] {U : GKCoordinates A g₁} [U.Presentation]
  {W : GKCoordinates B g₂} [R : W.Presentation]
  {φ : A →ₐc[ℂ] B} {j : g₂ →ₗ⁅ℂ⁆ g₁}
  {hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D)}
  {ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z)}
  {hp : AlgebraicPointsSeparate B} {Z : Representations.{0} U}

variable {ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra}


private theorem compact_property_of_corestriction
    (e : TransportedAction.Compact U W φ j hi ha hp Z ht)
    (Y : HC.{0} R.pair) (h : pairCoordinateTransport U W φ j hi ha hp Z = Y.obj)
    (p : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], TauCeti.Comodule ℂ B V → Prop)
    (h₀ : p (corestrictRationalComodule φ.toCoalgHom Z.coaction)) :
    p (ABPTV.inCoordinates R Y).coaction :=
  compact_predicate_of_transport e Y h p
    (Eq.mpr (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ p c) e) h₀)

end CompactTransport

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

set_option allowUnsafeReducibility true in
attribute [local reducible] zeroGradeModule

theorem lowest_type_on_zeroGradeObject {u : ℕ} (a : Fin u → ℝ) (ha : a = 0)
    (W : Representations.{0} (originalGradedLeviPair u a)) (hw : W.IsHarishChandra)
    (τ : CompactType (compactSymplecticCoordinateAlgebra u))
    (h : (originalNativeCompactWeightData u).IsLowest
      (corestrictRationalComodule (zeroGradeCoordinateEquiv a ha).toBialgHom.toCoalgHom W.coaction) τ) :
    (originalNativeCompactWeightData u).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation u) (zeroGradeObject a ha W hw)).coaction τ :=
  compact_property_of_corestriction (zeroGradeObject_compactAction a ha W hw)
    (zeroGradeObject a ha W hw) rfl (fun {_} _ _ c ↦ (originalNativeCompactWeightData u).IsLowest c τ) h

end ClassicalFPP.SectionFour
