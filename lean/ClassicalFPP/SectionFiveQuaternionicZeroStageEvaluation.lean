import ClassicalFPP.SectionFiveQuaternionicZeroStageComposite

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem zeroTransportEvaluation {A B C H g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {R : GKCoordinates H g} [R.Presentation] {p q f : LieSubalgebra ℂ g}
    {P : GKCoordinates A p} [P.Presentation] {Q : GKCoordinates B q} [Q.Presentation] {L : GKCoordinates C f} [L.Presentation]
    {N : OrdinaryInduction.NormalizedData R P} {M : OrdinaryInduction.NormalizedData R Q}
    {F : OrdinaryInduction.NormalizedData R L}
    {D : OrdinaryKnappSteinCoarseStage R p f P L N F}
    {D' : OrdinaryKnappSteinCoarseStage R q f Q L M F}
    {φ : A →ₐc[ℂ] B} {e : p ≃ₗ⁅ℂ⁆ q}
    [(coordinateRestrictedPair P φ).Presentation]
    {hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion}
    {ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap}
    {Z : Representations.{0} L}
    (a : CoarseZeroTransport D D' φ e hi ha Z) :
    let X := (D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z
    let Y := (D'.inner.parameterFunctor D'.zeroCharacter D'.coarse_bracket).obj Z
    let t := coordinateTransportLinear P Q φ e.symm.toLieHom hi ha X Y a.iso
    (D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z).comp t =
      D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z := by
  intro X Y t
  have h := coarseZeroTransport_composite a (LinearMap.id : X.V →ₗ[ℂ] X.V)
    (LinearMap.id : Z.V →ₗ[ℂ] Z.V)
    (D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z) (by rfl)
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using h

open ClassicalFPP.SectionSix
variable (s m : ℕ) (c d : Fin s → ℝ)
local notation "aL" => quaternionicResidualOrdinaryLevi s m c
local notation "bL" => quaternionicResidualOrdinaryLevi s m d
local notation "aK" => quaternionicResidualOrdinaryCompactCoordinates s m c
local notation "bK" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "aP" => quaternionicResidualOrdinaryLeviPair s m c
local notation "bP" => quaternionicResidualOrdinaryLeviPair s m d
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

private local instance (v : Fin s → ℝ) : CommRing (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := Algebra.toModule
private local instance (v : Fin s → ℝ) : HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : (quaternionicResidualOrdinaryLeviPair s m v).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m v

set_option maxHeartbeats 1400000 in
/-- Evaluation on the intermediate quaternionic module commutes with
transport of the coarse pair, before applying the tensor coordinates. -/
theorem quaternionicCoarseZeroTransport_evaluation
    (D : QuaternionicOrdinaryCoarseStage s m c)
    (D' : QuaternionicOrdinaryCoarseStage s m d)
    (φ : (aK) →ₐc[ℂ] (bK)) (e : (aL) ≃ₗ⁅ℂ⁆ (bL))
    [(coordinateRestrictedPair (aP) φ).Presentation]
    (hi : e.symm.toLieHom.comp (bP).inclusion = (coordinateRestrictedPair (aP) φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor (bK)).comp (bP).adjoint.coact =
      (coordinateRestrictedPair (aP) φ).adjoint.coact.comp e.symm.toLinearMap)
    (lam : Weight s)
    (a : CoarseZeroTransport D D' φ e hi ha
      (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0)) :
    let X := quaternionicCoarseZeroInduction s m c D lam
    let Y := quaternionicCoarseZeroInduction s m d D' lam
    let Z := quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0
    let t := coordinateTransportLinear (aP) (bP) φ e.symm.toLieHom hi ha X Y a.iso
    (D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z).comp t =
      D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z := by
  intro X Y Z t
  exact zeroTransportEvaluation a

end ClassicalFPP.SectionFive
