import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiscreteBlocks

/-! The hypotheses on the discrete series before the orthogonal induction. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open OrdinaryGrading OrdinaryGrading.SplitMatrices
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
    {D : CompactWeightData P}
    {e : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h}
    {o : PlaneSigns (rank α β) (zeroLength β) 0 1}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {R₁ : PairedLines (Fin (rank α β) × Bool) J₀} {Θ : Matrix J₀ J₀ ℂ}
    (M : MixedFrame C.fit e o R₁ Θ)
    {x : Fin (rank α β) → ℝ} {h : ℝ}

local notation "I₀" => moving C.degree x h

variable {j : Fin (rank α β)}
variable [MeasurableSpace K.K] [BorelSpace K.K] [PreconnectedSpace K.K]
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
  (D₀ : BottomLayerCartan D Q)
  (T : SpinTorus D e) {v : FullIndex s t 0 1 → ℝ}
  (Y : HC.{0} ρ.pair)


def DiscreteSeriesInputs : Prop :=
    ∀ {a b}, BlockOrders x (I₀) a b →
    ∀ [_pc : (splitLevi P (M.F.H a.val)).Presentation]
      [_pl₀ : (splitLevi P (M.F.H (face x a))).Presentation],
    ∀ (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin (rank α β) → ℂ) (rank α β))
      (U : CommonInner M.F (rationalStabilizerRestriction P.adjoint (M.F.H (face x a)))
        (2*M.n⁻¹) G (parameter 2 x) (parameter 2 (slope (I₀)))
        (splitLevi P (M.F.H (face x a))) a x (I₀))
      (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
        (rationalStabilizerCoordinate P.adjoint (M.F.H a.val))),
    (∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d)) →
    (∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val) →
    (∀ i, ((splitLevi P (M.F.H a.val)).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane C.fit (signedAxes e o) i)).val) →
    ∃ Z : Representations.{0} (splitLevi P (M.F.H a.val)),
      Z.IsIrreducible ∧
      M.DiscreteProduct a.val Z C.degree ∧
      (∃ d, Dominant (SignedOrder.line x (I₀) origin) d ∧
        IsSubquotient (ABPTV.inCoordinates ρ Y)
          (G.member Z (parameter 2 x) (parameter 2 (slope (I₀))) origin d)) ∧
      Integrals C M G Z rot U

open OrdinaryGrading.OrthogonalPlanes
include K in
theorem coefficient_of_product (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (T₀ : SpinTorus D e) (hl : ∀ i, 2 ≤ C.degree i) (hg : FullLinearSeries)
    (pl : Planes (multiplicity α β) C.degree x h)
    (data : DiscreteSeriesInputs C M (x := x) (h := h) Y) :
    CoefficientInputs C M (x := x) (h := h) Y := by
  intro a b ord pc pl' G U rot hflag hproj hrot
  obtain ⟨Z,hZ,hd,hs,hi⟩ := data ord G U rot hflag hproj hrot
  have hcirc := on_circles K M a.val hc T₀ Z
    (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hl i)) rot hrot (product M a.val Z hd)
  exact ⟨Z,hZ,hcirc.1,hcirc.2,blocks_of_product K M a Z T₀ hl hd hg pl,hs,hi⟩

#print axioms coefficient_of_product
end MixedFrame
end ClassicalFPP.SectionSeven
