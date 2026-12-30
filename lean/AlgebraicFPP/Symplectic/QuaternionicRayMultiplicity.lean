import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicImageForm
import AlgebraicFPP.Symplectic.SelectedImageForm
import AlgebraicFPP.Symplectic.QuaternionicSelectedLong
import AlgebraicFPP.Symplectic.QuaternionicPair
import AlgebraicFPP.Symplectic.QuaternionicPairing
import AlgebraicFPP.Symplectic.QuotientPairingForm
import AlgebraicFPP.Symplectic.ImageLowestForm
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation
import ClassicalFPP.SectionFiveQuaternionicMovingActionCore
import ClassicalFPP.SectionFiveInductionMultiplicity
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity
import ClassicalFPP.SectionThreeSelectedQuotientForm

/-! Finiteness of the compact multiplicity spaces on the quaternionic ray. -/


noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))
private theorem finite_intertwining_at_points
    {C U V K : Type} [CommRing C] [HopfAlgebra ℂ C] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (u : TauCeti.Comodule ℂ C U) (v : TauCeti.Comodule ℂ C V)
    (hf : Module.Finite ℂ (RationalComodule.homModule («A» := C) u v)) :
    Module.Finite ℂ (Representation.IntertwiningMap
      ((pointRepresentation u).comp ε) ((pointRepresentation v).comp ε)) := by
  letI := u
  letI := v
  letI : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ C U V) := hf
  exact Module.Finite.equiv (restrictionHomEquiv ε hε u v)

/-- Restriction of the compact coefficient space along separating points
preserves finite multiplicity. -/
private theorem compact_finite_on_points {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    {K : Type} [Group K]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily (B := ℂ ⊗[ℝ] A) (fun k ↦ (κ k).ofConv))
    (τ : CompactType (A))
    (T : Representations.{0} P)
    (hf : Module.Finite ℂ (RationalComodule.homModule
      («A» := ℂ ⊗[ℝ] A)
      (V := Fin τ.dim → ℂ) (W := T.V) τ.action T.coaction)) :
    FiniteDimensional ℂ (Representation.IntertwiningMap
      ((pointRepresentation τ.action).comp κ) ((pointRepresentation T.coaction).comp κ)) := by
  exact finite_intertwining_at_points
    (C := ℂ ⊗[ℝ] A)
    (K := K) (U := Fin τ.dim → ℂ) (V := T.V) κ hsep τ.action T.coaction hf

set_option maxHeartbeats 650000 in
theorem quaternionic_finite_at_compact (s m : ℕ) (lam : Weight s) (x : Fin s → ℝ)
    {K : Type} [Group K]
    (κ : K →* WithConv ((ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily (B := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) (fun k ↦ (κ k).ofConv))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) :
    let T := quaternionicResidualOrdinaryStandardModule s m lam x
    FiniteDimensional ℂ (Representation.IntertwiningMap
      ((pointRepresentation τ.action).comp κ) ((pointRepresentation T.coaction).comp κ)) := by
  intro T
  exact compact_finite_on_points (A := quaternionicCompactProductCoordinateAlgebra (s + m) s)
    (P := (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates) κ hsep τ T
    (quaternionicResidualOrdinaryStandardModule_compactHom_finite s m lam x
      (V := Fin τ.dim → ℂ) τ.action)

end ClassicalFPP.SectionFive
