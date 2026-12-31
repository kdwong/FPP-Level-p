import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneProjectedPair
import AlgebraicFPP.PlaneInitialSeries

/-! Ordinary induction at the real Cartan parameter of the SR–V correspondence. -/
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
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
open OrdinaryGrading.SplitMatrices Representations SignedOrder


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

/-- SR–V 4.1(c), 4.2 and 4.3 on a real orthogonal ideal in a
reductive group. The ambient irreducible occurs in the ordinary
standard module. We specify the action of the ideal on this standard
module, allowing an arbitrary second tensor factor. -/
def OrdinaryPlaneCorrespondence : Prop :=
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
  (Y : HC.{0} ρ.pair)
  (_hy : Simple Y) (_hg : _T.Genuine Y)
  (U : RestrictedModule (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (_hm : U.IsMultiple (ABPTV.inCoordinates ρ Y))
  (u w : Fin r ⊕ Fin b → ℝ) (_pair : ProjectedPair o U u w)
  (γ x : Fin r → ℝ) (_hγ : ∀ i, 0 < γ i) (_hx : ∀ i, 0 ≤ x i)
  (_cartan : PlaneCartan (b-r) u w γ (fun i ↦ 2*x i))
  (M : MixedFrame fit (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD)) o
    (pairedRows fit o) (orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b))),
  M.F.L = signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b) →
  ∀ (a : Grade r) [pc : (splitLevi P (M.F.H a.val)).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin r → ℂ) r),
    (∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d)) →
    (∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val) →
    ∃ k : Fin r → ℕ, (∀ i, (k i : ℝ) = 2 * γ i + 1) ∧
    ∃ Z : Representations.{0} (splitLevi P (M.F.H a.val)),
      Z.IsIrreducible ∧ M.DiscreteProduct a.val Z k ∧
      ∃ d, Dominant x d ∧ U.OccursInStandard (G.series Z (parameter 2 x) d)

end ClassicalFPP.SectionSeven
