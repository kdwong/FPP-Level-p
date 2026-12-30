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

set_option maxHeartbeats 1900000 in
/-- Compatibility of the intermediate transport with ordinary evaluation
in the fixed tensor coordinates of the given permutation of the planes. -/
theorem quaternionicChamber_transport_composite
    (D : QuaternionicOrdinaryCoarseStage s m c)
    (D' : QuaternionicOrdinaryCoarseStage s m d)
    (φ : (aK) →ₐc[ℂ] (bK)) (e : (aL) ≃ₗ⁅ℂ⁆ (bL))
    [(coordinateRestrictedPair (aP) φ).Presentation]
    (hi : e.symm.toLieHom.comp (bP).inclusion = (coordinateRestrictedPair (aP) φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor (bK)).comp (bP).adjoint.coact =
      (coordinateRestrictedPair (aP) φ).adjoint.coact.comp e.symm.toLinearMap)
    (lam : Weight s) (a : QuaternionicOrdinaryChamber s)
    (t : CoarseZeroTransport D D' φ e hi ha
      (quaternionicResidualOrdinaryNormalizedCoefficient s m (quaternionicChamberDegrees a lam) 0))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (r : V →ₗ[ℂ] (quaternionicCoarseZeroInduction s m c D (quaternionicChamberDegrees a lam)).V)
    (f : V →ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))) :
    let X := quaternionicCoarseZeroInduction s m c D (quaternionicChamberDegrees a lam)
    let Y := quaternionicCoarseZeroInduction s m d D' (quaternionicChamberDegrees a lam)
    let Z := quaternionicResidualOrdinaryNormalizedCoefficient s m (quaternionicChamberDegrees a lam) 0
    let k := (quaternionicChamberFibreCoordinates s m lam a).toLinearMap
    let b := coordinateTransportLinear (aP) (bP) φ e.symm.toLieHom hi ha X Y t.iso
    k.comp ((D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z).comp r) = f →
      k.comp ((D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z).comp (b.comp r)) = f := by
  intro X Y Z k b h
  letI : AddCommGroup (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have H := coarseZeroTransport_composite t (V := V)
    (W := ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)) r k f h
  exact H

end ClassicalFPP.SectionFive
