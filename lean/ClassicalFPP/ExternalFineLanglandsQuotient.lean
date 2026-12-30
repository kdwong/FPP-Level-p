import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.ExternalDiscreteSeriesInduction

/-! The authorized Langlands realization used in SR--V, Proposition
4.1(a,c) and Theorem 4.3, pp. 1088--1090. This retains the quotient
selection after placing the continuous parameter in the closed positive
chamber. The fine character is chosen in the prescribed lowest compact
type; it is not held fixed while the chamber is changed.

The statements are explicit external hypotheses, reusable independently
of Lemma 4.4. No global axiom is introduced. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}

namespace InductionGeometry

variable (I : InductionGeometry G O T)

/-- Occurrence in the actual restriction of a prescribed compact Levi
type to the common compact Cartan, with all finite components retained. -/
def FineOccurs (gamma : Representations.{u} I.cartanPair) (delta : LeviCompactType B) : Prop :=
  ∃ f : gamma.V →ₗ[ℂ] (Fin delta.dim → ℂ), f ≠ 0 ∧
    (corestrictRationalComodule I.data.inner.parabolicData.compact.coordinate.toCoalgHom
      delta.action).coact.comp f = (f.rTensor T).comp gamma.coact

/-- Changing the ordinary real parabolic retains the actual Levi and
compact Cartan pairs and all three compact subgroup inclusions. These
are equalities of rational coordinate maps, including finite components. -/
def SameCompactRestrictions (J : InductionGeometry G O T) : Prop :=
  J.leviPair = I.leviPair ∧ J.cartanPair = I.cartanPair ∧
  J.data.outer.parabolicData.compact.coordinate = I.data.outer.parabolicData.compact.coordinate ∧
  J.data.inner.parabolicData.compact.coordinate = I.data.inner.parabolicData.compact.coordinate ∧
  J.data.cartan.compact.coordinate = I.data.cartan.compact.coordinate

/-- The supplied SR--V 4.1--4.3 realization for the same selected Levi
correspondent. The ordinary parabolic is CHOSEN with the continuous
parameter; dominance is not asserted for an arbitrary previously fixed
ordinary parabolic. The actual ordinary-Levi and common-Cartan pairs
are retained, together with the explicit supplied 4.2 and 4.3 statements.
The fine character is chosen in the prescribed lowest compact type.
There is no regularity or nonzero-coordinate hypothesis. -/
def LanglandsRealizationStatement : Prop :=
  ∀ (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X), L.lambdaA = alpha →
    ∃ J : InductionGeometry G O T,
      I.SameCompactRestrictions J ∧
      ∃ K : HalfRootData J,
        K.Proposition42ForwardStatement ∧ K.Theorem43QuotientStatement ∧
        ∃ gamma : Representations.{u} J.cartanPair,
          IsFineAt gamma (G.lambda - G.rhoU) ∧
          J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
          ∃ nu : Module.Dual ℂ G.splitSpace, J.IsDominant nu ∧
            ∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
              Function.Surjective (Representations.linearMap f)

/-- The authorized SR--V statements give an actual ordinary-induction
quotient onto the given X. No quotient realization of its selected Levi
correspondent is left as an additional premise. The fine occurrence,
the discrete coefficient and the continuous parameter are retained. -/
theorem exists_prescribed_quotient_of_srv
    (hSRV : I.LanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X) (halpha : L.lambdaA = alpha) :
    ∃ J : InductionGeometry G O T,
      I.SameCompactRestrictions J ∧
      ∃ (K : HalfRootData J) (gamma : Representations.{u} J.cartanPair),
        IsFineAt gamma (G.lambda - G.rhoU) ∧
        J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
        (J.data.discreteCoefficient K.tau gamma).IsHarishChandra ∧
        (J.data.discreteCoefficient K.tau gamma).IsIrreducible ∧
        ∃ nu : Module.Dual ℂ G.splitSpace, J.IsDominant nu ∧
          (∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap f)) ∧
          ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
            (J.data.ordinaryFrom (J.data.discreteCoefficient K.tau gamma) nu) := by
  obtain ⟨J, hcompact, K, h42, h43, gamma, hgamma, hocc, nu, hnu, f, hf⟩ :=
    hSRV h23 X L halpha
  have hprojection : C.IsLambdaA L.weight alpha := by
    simpa only [halpha] using L.projection
  obtain ⟨hHC, hI⟩ := K.discrete_coefficient_properties h42
    L.lowestType L.weight L.highest hprojection gamma hgamma
  exact ⟨J, hcompact, K, gamma, hgamma, hocc, hHC, hI, nu, hnu, ⟨f, hf⟩,
    h43 h23 X L halpha gamma hgamma nu hnu ⟨f, hf⟩⟩

end InductionGeometry
end ClassicalFPP.OrdinaryInduction.SRV

namespace ClassicalFPP.OrdinaryInduction.ZeroFinePrincipalData

open SectionFour Langlands.RealCoveringGroups

variable {r : ℕ} {B₀ t : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  [LieRing t] [LieAlgebra ℂ t] {T : GKCoordinates B₀ t} [T.Presentation]
  (N : ZeroFinePrincipalData r T)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- The closed positive chamber for the fixed original symplectic
minimal real parabolic: the real coordinates decrease and are nonnegative. -/
def IsDominant (nu : Module.Dual ℂ (Fin r → ℂ)) : Prop :=
  Antitone (fun i ↦ (splitCoordinate nu i).re) ∧ ∀ i, 0 ≤ (splitCoordinate nu i).re

/-- The zero-compact-parameter Langlands realization, retaining the
actual lowest compact type, quotient map and Harish--Chandra parameter.
It also applies in rank zero and on every wall of the closed chamber. -/
def Proposition41LanglandsStatement : Prop :=
  ∀ (Y : Langlands.HarishChandra.HC.{0} (splitSymplecticPair r))
    (mu : Fin r → ℤ) (hmu : Antitone mu)
    (delta : CompactType (compactSymplecticCoordinateAlgebra r)),
    (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible →
    (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction delta →
    (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r (fun i ↦ (mu i : ℂ))) →
    IsCompactParameter mu 0 →
    ∃ gamma : Representations.{0} T, IsFineAt gamma 0 ∧
      Module.finrank ℂ gamma.V = 1 ∧ N.FineOccurs gamma delta ∧
      ∃ nu : Module.Dual ℂ (Fin r → ℂ), IsDominant nu ∧
        (∃ f : N.principal gamma nu ⟶ Y.obj,
          Function.Surjective (Representations.linearMap f)) ∧
        HasInfinitesimalCharacter Y.obj.lieAction
          ((originalLowestPositiveCartan r mu hmu).centralCharacter (parameterWeight nu))

/-- For the same prescribed representation with real infinitesimal
character, the supplied Langlands quotient has actual real split
coordinates. Their nonnegative values are its absolute infinitesimal
spectrum; no spectral value is assigned to a substitute representation. -/
theorem exists_quotient_real_spectrum
    (hSRV : N.Proposition41LanglandsStatement)
    (Y : Langlands.HarishChandra.HC.{0} (splitSymplecticPair r))
    (mu : Fin r → ℤ) (hmu : Antitone mu)
    (delta : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction delta)
    (hdelta : (originalNativeCompactWeightData r).IsHighestWeight delta
      (originalNativeCompactWeight r (fun i ↦ (mu i : ℂ))))
    (hzero : IsCompactParameter mu 0)
    (psi : Module.Dual ℂ (originalNativeFullCartan r))
    (hpsi : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan r mu hmu).centralCharacter psi))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr psi i).im = 0) :
    ∃ (gamma : Representations.{0} T) (nu : Module.Dual ℂ (Fin r → ℂ)),
      IsFineAt gamma 0 ∧ Module.finrank ℂ gamma.V = 1 ∧ N.FineOccurs gamma delta ∧
      IsDominant nu ∧
      (∃ f : N.principal gamma nu ⟶ Y.obj,
        Function.Surjective (Representations.linearMap f)) ∧
      (∀ i, (splitCoordinate nu i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) psi =
        Finset.univ.val.map (fun i ↦ (splitCoordinate nu i).re) := by
  obtain ⟨gamma, hgamma, hdim, hocc, nu, hdom, hquot, hnu⟩ :=
    hSRV Y mu hmu delta hY hlow hdelta hzero
  letI : Nontrivial Y.obj.V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.obj.V)
  have he : (originalLowestPositiveCartan r mu hmu).centralCharacter psi =
      (originalLowestPositiveCartan r mu hmu).centralCharacter (parameterWeight nu) := by
    ext z
    exact smul_left_injective ℂ hv ((hpsi z v).symm.trans (hnu z v))
  obtain ⟨hnureal, hspectrum⟩ := originalNative_centralCharacter_real_absoluteSpectrum
    r mu hmu (parameterWeight nu) psi he.symm hreal
  refine ⟨gamma, nu, hgamma, hdim, hocc, hdom, hquot, ?_, hspectrum.symm.trans ?_⟩
  · simpa only [parameterWeight_coordinates] using hnureal
  · unfold coordinateAbsoluteRealSpectrum
    congr 1
    funext i
    rw [parameterWeight_coordinates, abs_of_nonneg (hdom.2 i)]

end ClassicalFPP.OrdinaryInduction.ZeroFinePrincipalData
