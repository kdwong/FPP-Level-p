import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualCoefficient
import AlgebraicFPP.PlaneActualCartan
import AlgebraicFPP.PlaneFamilySeries

/-! The plane family in the prescribed irreducible module. -/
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

include D₀ in
theorem family {a : Grade (rank α β)}
    [pc : (splitLevi P (M.F.H a.val)).Presentation]
      [pl₀ : (splitLevi P (M.F.H (face x a))).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin (rank α β) → ℂ) (rank α β))
      (U : CommonInner M.F (rationalStabilizerRestriction P.adjoint (M.F.H (face x a)))
        (2*M.n⁻¹) G (parameter 2 x) (parameter 2 (slope (I₀)))
        (splitLevi P (M.F.H (face x a))) a x (I₀))
      (rot : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ
        (rationalStabilizerCoordinate P.adjoint (M.F.H a.val)))
    (hflag : ∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d))
    (hproj : ∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val)
    (hrot : ∀ i, ((splitLevi P (M.F.H a.val)).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane C.fit (signedAxes e o) i)).val)
    (pr : Parameters C v x)
    (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    {b : Grade (rank α β)} (orders : BlockOrders x (I₀) a b)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (inner : Inner P) (hcoord : PlaneCoordinates D e)
    (hz : ∀ W, atPoint T.z P.adjoint W = W)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis e.dualBasis)))
    (hrank : Fintype.card J₀ + 1 = 4*rank α β + 2*(SectionSeven.multiplicity α β+1))
    (hy : Simple Y) (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hχ : ∃ C : PositiveCartan (ℂ ⊗[ℝ] g), C.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρ Y).action)
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))
    (data : AtOrigin K C M (x := x) (h := h) G Z rot μ τ j Y)
    (int : Integrals C M G Z rot U) :
    ∃ (S : Ray → Representations.{0} P.pairCoordinates)
      (J : Ray → HC.{0} ρ.pair)
      (_ : PlaneFamily C x h j P K.complexPoints S (fun u ↦ ABPTV.inCoordinates ρ (J u)) μ τ),
      J origin = Y := by
  obtain ⟨hZ,hzero,R,⟨trial,ho'⟩,prod,hs⟩ := data
  obtain ⟨L,root,ht,fin,split,hi⟩ := int
  have hodd : Fintype.card trial.I + 1 = 2*rank α β + 2*(SectionSeven.multiplicity α β+1) := by
    unfold SectionSeven.multiplicity
    have := C.fit
    omega
  cases R with
  | mk u row F pair spin dim σ A₀ hp target torus eigen b₀ hb J hr =>
    obtain ⟨J₂,Q₂,hJ,_⟩ := PlaneFlags.exceptional_on_ray K C D₀ e T o Z G M.nz M.perp M.norm
      pr gap hj orders hP h24 inner hcoord hz hμ hZ hzero hflag hproj
      u row F pair spin dim σ A₀ hp target torus eigen b₀ hb J rot hr hrot
      L M.W M.realLie M.turns trial hrank hodd root ht U fin split M.signs M.columns
      M.tangent M.realColumns prod hi Y hy ho hχ hs
    exact ⟨_,J₂,Q₂,hJ⟩

#print axioms family
end MixedFrame
end ClassicalFPP.SectionSeven
