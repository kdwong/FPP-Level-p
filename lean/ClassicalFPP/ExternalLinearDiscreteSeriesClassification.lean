import ClassicalFPP.ExternalFineLanglandsQuotient
import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.FiniteOrderPairCharacters

/-! The explicitly authorized SR--V Proposition 4.2, in the coordinate
form of Harish--Chandra's discrete-series parametrization for a linear
Levi whose general linear factors have dimensions one or two.

At compact parameter rho_M the rank-one parameters are (1/2,-1/2),
so the actual discrete coefficient is a tensor product of D_2 planes
and the given order-two compact character. The conclusion specifies
the full Lie and rational compact actions on a basis of that SAME
coefficient. The statement is reusable and is an explicit external
hypothesis; no global axiom or Lemma 4.4 assertion is introduced.

Reference: Salamanca--Riba--Vogan, Proposition 4.2(b,c) and its proof,
Annals of Mathematics 148 (1998), p. 1089, https://emis.de/ft/50746.
-/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour

/-- The restriction of an actual order-two compact character, with its
zero infinitesimal extension to the target Cartan pair. -/
def squareOneModuleAlong
    {B T h : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing T] [HopfAlgebra ℂ T] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates T h) [P.Presentation] (r : B →ₐc[ℂ] T) (chi : GroupLike ℂ B)
    (hchi : (chi : B) ^ 2 = 1) : Representations.{0} P :=
  squareOneGKModule P ⟨r (chi : B), chi.isGroupLikeElem_val.map r⟩ (by
    change r (chi : B) ^ 2 = 1
    rw [← map_pow, hchi, map_one])

namespace SRV.InductionGeometry

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B O₀ T g₀ QI : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O₀] [HopfAlgebra ℝ O₀]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}
  [Fintype QI] [DecidableEq QI]
  (F : QI → Type) [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
  (I : InductionGeometry G (ℂ ⊗[ℝ] O₀) T)

/-- Equality of characters on the residual sign subgroup of the full
common compact Cartan. This subgroup consists precisely of the points
whose paired-plane matrices are identities. The one-dimensional
orthogonal factors give all its remaining components. -/
def HasLineCharacter
    (coordinates : LinearLeviCoordinates F I.leviPair)
    (K : HalfRootData I) (gamma : Representations.{0} I.cartanPair)
    (chi : GroupLike ℂ (ℂ ⊗[ℝ] O₀)) : Prop :=
  ∀ p : T →ₐ[ℂ] ℂ,
    (∀ q : LinearLeviPlaneIndices F,
      (((coordinates.matrix q.val).map
        (Algebra.TensorProduct.includeRight : O₀ →ₐ[ℝ] ℂ ⊗[ℝ] O₀)).map
          (p.comp I.data.cartan.compact.coordinate.toAlgHom)) = 1) →
    ∀ v : gamma.V,
      LinearMap.tensorComponent p.toLinearMap ((pairCharacterTwist K.tau gamma).coact v) =
        p (I.data.cartan.compact.coordinate (chi : ℂ ⊗[ℝ] O₀)) • v

/-- The direct classification at parameter rho_M. The hypotheses
identify the full actual linear Levi and the same common Cartan in
the given SRV geometry. The coefficient in the conclusion is the
actual normalized compact-Cartan induction already used by SRV 4.3.
No comparison of that coefficient is left as a hypothesis. -/
def LinearDiscreteSeriesClassificationStatement : Prop :=
  ∀ coordinates : LinearLeviCoordinates F I.leviPair,
    (∀ H : G.cartan,
      G.lambda H = ∑ q : LinearLeviPlaneIndices F,
        (LinearLeviCoordinates.compactParameter F I.leviPair coordinates q)
          (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H)) →
    (∀ (H : G.cartan) (q : LinearLeviPlaneIndices F),
      let X := SectionFour.RealPlane.planeIsotropicLieMatrix
        ((LinearLeviCoordinates.plane F I.leviPair coordinates q) (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H))
      X 0 1 = 0 ∧ X 1 0 = 0) →
    ∀ K : HalfRootData I, K.Proposition42ForwardStatement →
    ∀ gamma : Representations.{0} I.cartanPair,
      IsFineAt gamma (G.lambda - G.rhoU) →
    ∀ (chi : GroupLike ℂ (ℂ ⊗[ℝ] O₀)), (chi : ℂ ⊗[ℝ] O₀) ^ 2 = 1 →
      I.HasLineCharacter F coordinates K gamma chi →
      Nonempty (DiscretePlaneTensorRealization
        (I.data.discreteCoefficient K.tau gamma) (fun _ ↦ 2)
        (LinearLeviCoordinates.plane F I.leviPair coordinates) coordinates.compact chi)

/-- Application of the authorized classification to the prescribed
coefficient. The continuous parameter and ordinary-induction functor
are unchanged. -/
theorem prescribed_quotient_with_discrete_planes
    (hclass : LinearDiscreteSeriesClassificationStatement F I)
    (coordinates : LinearLeviCoordinates F I.leviPair)
    (hparameter : ∀ H : G.cartan,
      G.lambda H = ∑ q : LinearLeviPlaneIndices F,
        (LinearLeviCoordinates.compactParameter F I.leviPair coordinates q)
          (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H))
    (hcartan : ∀ (H : G.cartan) (q : LinearLeviPlaneIndices F),
      let X := SectionFour.RealPlane.planeIsotropicLieMatrix
        ((LinearLeviCoordinates.plane F I.leviPair coordinates q) (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H))
      X 0 1 = 0 ∧ X 1 0 = 0)
    (K : HalfRootData I) (h42 : K.Proposition42ForwardStatement)
    (gamma : Representations.{0} I.cartanPair)
    (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
    (chi : GroupLike ℂ (ℂ ⊗[ℝ] O₀)) (hchi : (chi : ℂ ⊗[ℝ] O₀) ^ 2 = 1)
    (hcompensated : I.HasLineCharacter F coordinates K gamma chi)
    (nu : Module.Dual ℂ G.splitSpace) (X : Representations.{0} P.pairCoordinates)
    (hquotient : ComparisonData.IsPrescribedQuotient X
      (I.data.ordinaryFrom (I.data.discreteCoefficient K.tau gamma) nu)) :
    Nonempty (DiscretePlaneTensorRealization
      (I.data.discreteCoefficient K.tau gamma) (fun _ ↦ 2)
      (LinearLeviCoordinates.plane F I.leviPair coordinates) coordinates.compact chi) ∧
      ComparisonData.IsPrescribedQuotient X
        (I.data.ordinaryFrom (I.data.discreteCoefficient K.tau gamma) nu) :=
  ⟨hclass coordinates hparameter hcartan K h42 gamma hgamma chi hchi hcompensated, hquotient⟩

end SRV.InductionGeometry
end ClassicalFPP.OrdinaryInduction
