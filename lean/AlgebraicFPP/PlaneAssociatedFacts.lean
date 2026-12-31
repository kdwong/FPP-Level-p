import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFactorApplication
import AlgebraicFPP.PlaneOrdinaryProduct

/-! Ordinary discrete induction for the real orthogonal Lie algebra in even by odd signature. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
open OrdinaryGrading.SplitMatrices Representations SignedOrder

/-- The commuting algebra, normalized associated integrals and the
standard image theorem, in matrix coordinates of even by odd signature.
The formulation concerns every discrete coefficient and every order.
No lowest weight of the ambient group or choice of a cut is prescribed. -/
def AssociatedPlaneIntegrals : Prop :=
  ∀ {r b : ℕ} (fit : r ≤ b)
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K] [MeasurableSpace K.K] [BorelSpace K.K]
  (o : PlaneSigns r b 0 1)
  (_hr : P.AdjointDefinedOverReal) (_hn : D.HasKillingNorm)
  (_T : SpinTorus D (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD)))
  (M : MixedFrame fit (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD)) o
    (pairedRows fit o) (orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b))),
  M.F.L = signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b) →
  ∀ (a : Grade r) [pc : (splitLevi P (M.F.H a.val)).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin r → ℂ) r)
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ (rationalStabilizerCoordinate P.adjoint (M.F.H a.val))),
    (∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d)) →
    (∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val) →
    (∀ i, ((splitLevi P (M.F.H a.val)).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane fit (signedAxes (Basis.ofEquivFun
        (signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD)) o) i)).val) →
    ∀ l : Fin r → ℕ, (∀ i, 2 ≤ l i) →
    ∀ Z : Representations.{0} (splitLevi P (M.F.H a.val)),
      Z.IsIrreducible → M.DiscreteProduct a.val Z l → M.StandardFactors G Z rot

#print axioms AssociatedPlaneIntegrals
end ClassicalFPP.SectionSeven
