import AlgebraicFPP.RealStandardPairing
import AlgebraicFPP.CartanTwistGroups

/-! The Hermitian criterion from ordinary induction at real parameters. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.OrdinaryInduction ClassicalFPP.SectionSeven
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5200
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

/-- A realization as a subquotient of normalized real parabolic induction.
The inducing representation is admissible with a positive infinitesimally
invariant form, the split parameter is real, a specified compact type has
inducing multiplicity one, and the normalized exchange operators are
regular in both directions away from the specified hyperplanes. -/
inductive RealStandardSubquotient (h : CartanEquivariant P) (X : HC.{0} R.pair) : Prop where
  | induced {B l a : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
      [AddCommGroup a] [Module ℂ a] {L : GKCoordinates B l} [L.Presentation]
      (N : NormalizedData P.pairCoordinates L) (Z : Representations.{0} L)
      (S : OrdinaryInduction.SplitData N a) (ν : Module.Dual ℂ a)
      (Y : g₀) (hy : P.theta Y = -Y)
      (hq : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
      (hinter : ∀ U : N.parabolicData.parabolic, U.val ∈ P.k →
        U ∈ N.parabolicData.parabolicPair.inclusion.range)
      (hsurj : Function.Surjective N.parabolicData.projection)
      (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
      (hν : ∀ (U : N.parabolicData.parabolic) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W →
        (ν (S.projection U)).im = 0)
      (hZ : Z.CompactAdmissible)
      (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
      (hskew : ∀ (U : N.parabolicData.parabolic) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → ∀ x y,
        b (Z.action (N.parabolicData.projection U) x) y + b x (Z.action (N.parabolicData.projection U) y) = 0)
      (he : N.HasRegularExchange Z S h Y hy hq)
      (hx : Representations.IsSubquotient (inCoordinates (P := P.pairCoordinates) R X)
        ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z))
      (δ : CompactType A₀) (ho : δ.Occurs (inCoordinates (P := P.pairCoordinates) R X).coaction)
      (hm : CartanPair.InducingMultiplicityOne L N.parabolicData.compact.coordinate Z δ.action)

/-- For such a simple subquotient the form for the compact real form
is obtained without assuming the Hermitian criterion. -/
theorem RealStandardSubquotient.compactPairing
    {h : CartanEquivariant P} {X : HC.{0} R.pair} (r : RealStandardSubquotient h X)
    (K : CompactRealization A₀) (hr : P.AdjointDefinedOverReal) (hi : Simple X) :
    HasCompactRealFormPairing (P := P) X := by
  cases r with
  | induced N Z S ν Y hy hq hinter hsurj hl hν hZ b hs hb hskew he hx δ ho hm =>
    exact N.compactRealFormPairing_of_split_induction Z K S ν hr h Y hy hq hinter
      hsurj hl hν hZ b hs hb hskew he X hi hx δ ho hm

/-- The ordinary classification and generic exchange hypotheses
required here for all simple modules of real infinitesimal character. -/
def RealStandardRealizationStatement (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ (X : HC.{0} R.pair) (C : PositiveCartan (ℂ ⊗[ℝ] g₀)), Simple X →
    C.HasRealInfinitesimalCharacter X.obj.lieAction →
    ∀ h : CartanEquivariant P, RealStandardSubquotient h X

/-- The ordinary classification with the stated regular exchange
operators supplies the compact real form on all selected modules. -/
theorem CompactRealization.pairing_of_real_standards (K : CompactRealization A₀)
    (hr : P.AdjointDefinedOverReal)
    (hc : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hs : RealStandardRealizationStatement (R := R) P) :
    CompactRealFormPairingStatement (R := R) P := by
  intro X C hi hχ
  exact (hs X C hi hχ (cartanEquivariant_of_connected (P := P) hc)).compactPairing K hr hi

/-- Theorem 2.4 under the ordinary realization and exchange hypotheses. -/
theorem CompactRealization.hermitianCriterion_of_real_standards (K : CompactRealization A₀)
    (hr : P.AdjointDefinedOverReal)
    (hc : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hs : RealStandardRealizationStatement (R := R) P) :
    HermitianCriterionStatement.{0,0,0} (R := R) P :=
  K.hermitianCriterion hr (K.pairing_of_real_standards hr hc hs)

end ClassicalFPP.ABPTV
