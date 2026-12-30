import ClassicalFPP.SectionFiveQuaternionicCoarseStageComparison
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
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

/-- Transport of the zero-parameter induction through a change of the
coarse pair, with fixed fine coefficient. The isomorphism preserves
evaluation in this coefficient. -/
structure CoarseZeroTransport {A B C H g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {R : GKCoordinates H g} [R.Presentation] {p q f : LieSubalgebra ℂ g}
    {P : GKCoordinates A p} [P.Presentation] {Q : GKCoordinates B q} [Q.Presentation] {L : GKCoordinates C f} [L.Presentation]
    {N : OrdinaryInduction.NormalizedData R P} {M : OrdinaryInduction.NormalizedData R Q}
    {F : OrdinaryInduction.NormalizedData R L}
    (D : OrdinaryKnappSteinCoarseStage R p f P L N F)
    (D' : OrdinaryKnappSteinCoarseStage R q f Q L M F)
    (φ : A →ₐc[ℂ] B) (e : p ≃ₗ⁅ℂ⁆ q)
    [(coordinateRestrictedPair P φ).Presentation]
    (hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap)
    (Z : Representations.{0} L) where
  iso :
    let T := Representations.restrictCompactFunctor (coordinatePairRestriction P φ) ⋙
      Representations.restrictLieFunctor e.symm.toLieHom hi ha
    let X := (D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z
    let Y := (D'.inner.parameterFunctor D'.zeroCharacter D'.coarse_bracket).obj Z
    T.obj X ≅ Y
  evaluation :
    let X := (D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z
    ∀ z : X.V,
      D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z
        (Representations.linearMap iso.hom z) =
          D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z z

/-- Coordinate transport for induction in stages at parameter zero. -/
def coarseStage_zero_transport {A B C H g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {R : GKCoordinates H g} [R.Presentation] {p q f : LieSubalgebra ℂ g}
    {P : GKCoordinates A p} [P.Presentation] {Q : GKCoordinates B q} [Q.Presentation] {L : GKCoordinates C f} [L.Presentation]
    {N : OrdinaryInduction.NormalizedData R P} {M : OrdinaryInduction.NormalizedData R Q}
    {F : OrdinaryInduction.NormalizedData R L}
    (D : OrdinaryKnappSteinCoarseStage R p f P L N F)
    (D' : OrdinaryKnappSteinCoarseStage R q f Q L M F)
    (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A) (e : p ≃ₗ⁅ℂ⁆ q)
    [(coordinateRestrictedPair P φ).Presentation] [(coordinateRestrictedPair Q ψ).Presentation]
    (hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap)
    (hj : e.toLieHom.comp P.inclusion = (coordinateRestrictedPair Q ψ).inclusion)
    (hb : (e.toLinearMap.rTensor A).comp P.adjoint.coact =
      (coordinateRestrictedPair Q ψ).adjoint.coact.comp e.toLinearMap)
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hφψ : φ.comp ψ = BialgHom.id ℂ B)
    (he : ∀ x : p, (e x).val = x.val)
    (hq : Function.Surjective N.parabolicData.compact.coordinate)
    (hc : φ.comp N.parabolicData.compact.coordinate = M.parabolicData.compact.coordinate)
    (Z : Representations.{0} L) :
    CoarseZeroTransport D D' φ e hi ha Z := by
  have h := coarseStage_zero_iso D D' φ ψ e hi ha hj hb hψφ hφψ he hq hc Z
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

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

set_option maxHeartbeats 3400000 in
/-- The canonical compact restriction and the equality of the two
ambient Levi inclusions identify zero-parameter inductions, preserving
evaluation in the fine coefficient. -/
def quaternionicCoarseZeroTransport
    (D : QuaternionicOrdinaryCoarseStage s m c)
    (D' : QuaternionicOrdinaryCoarseStage s m d)
    (φ : (aK) →ₐc[ℂ] (bK)) (ψ : (bK) →ₐc[ℂ] (aK)) (e : (aL) ≃ₗ⁅ℂ⁆ (bL))
    [(coordinateRestrictedPair (aP) φ).Presentation] [(coordinateRestrictedPair (bP) ψ).Presentation]
    (hi : e.symm.toLieHom.comp (bP).inclusion = (coordinateRestrictedPair (aP) φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor (bK)).comp (bP).adjoint.coact =
      (coordinateRestrictedPair (aP) φ).adjoint.coact.comp e.symm.toLinearMap)
    (hj : e.toLieHom.comp (aP).inclusion = (coordinateRestrictedPair (bP) ψ).inclusion)
    (hb : (e.toLinearMap.rTensor (aK)).comp (aP).adjoint.coact =
      (coordinateRestrictedPair (bP) ψ).adjoint.coact.comp e.toLinearMap)
    (hψφ : ψ.comp φ = BialgHom.id ℂ (aK)) (hφψ : φ.comp ψ = BialgHom.id ℂ (bK))
    (he : ∀ x : (aL), (e x).val = x.val)
    (hc : φ.comp (quaternionicLieCentralizerRestriction (s + m) s
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m c)).hom =
      (quaternionicLieCentralizerRestriction (s + m) s
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)).hom)
    (lam : Weight s) :
    CoarseZeroTransport D D' φ e hi ha
      (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0) := by
  have hCoordinateCompatibility
      {A B C : Type} [CommRing A] [HopfAlgebra ℂ A]
      [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
      (f f' : A →ₐc[ℂ] B) (g g' : A →ₐc[ℂ] C) (e : B →ₐc[ℂ] C)
      (hf : f = f') (hg : g = g') (hs : Function.Surjective f') (he : e.comp f' = g') :
      Function.Surjective f ∧ e.comp f = g := by
    rw [hf, hg]
    exact ⟨hs, he⟩
  have hMaps := hCoordinateCompatibility _ _ _ _ φ
    (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m c)
    (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m d)
    (quaternionicLieCentralizerRestriction_surjective (s + m) s
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m c)) hc
  letI : FiniteDimensional ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := inferInstance
  exact coarseStage_zero_transport D D' φ ψ e hi ha hj hb hψφ hφψ he hMaps.1 hMaps.2
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0)

end ClassicalFPP.SectionFive
