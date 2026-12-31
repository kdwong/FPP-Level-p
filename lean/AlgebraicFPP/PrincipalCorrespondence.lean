import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalProjection
import AlgebraicFPP.PrincipalZeroProjection
import AlgebraicFPP.PrincipalFineType
import AlgebraicFPP.PrincipalOriented

/-! Ordinary principal series in the split signatures. -/
noncomputable section
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4100
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open Axes CategoryTheory OrdinaryGrading.OrthogonalAxes OrdinaryGrading SplitMatrices SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


/-- SR–V Proposition 4.1(c), with the inducing data taken in dominant
Langlands order. The parameter is given on an oriented split Cartan. -/
def SplitOrdinaryCorrespondence : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (_hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (_hN : D.HasKillingNorm) (_hp : HasSignatureAction P)
  (_hc : ∀ t : ℂ ⊗[ℝ] A₀, t*t = t → t = 0 ∨ t = 1)
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  {c d : ℕ} (_hc₀ : 0 < c) (_hd : d ≤ 1)
  (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
  (M : LineAxes P hθ f)
  (X : HC.{0} ρP.pair) (μ : CompactType A₀)
  (_hs : Simple X) (_hl : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (χ : Dual ℂ D.h) (_hw : D.IsHighestWeight μ χ) (_hz : AtZeroProjection P D χ)
  (x : Fin c → ℝ) (_ho : OrientedSpectrum f X.obj.lieAction x)
  (_hx : ∀ i, 0 ≤ x i)
  (y : Fin c → ℝ) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
  (_hsort : ∀ i j, x i < x j → y i < y j),
  let q := initial hy hi
  let H := M.F.H q.val
  letI := splitLeviPresentation P H K hP (M.F.real _)
  ∀ G₁ : PlaneFlags P (splitLevi P H) (Fin c → ℂ) c,
    (∀ b, IsFlag P (rationalStabilizerRestriction P.adjoint H) (M.F.H b.val) (G₁.flag b)) →
    (∀ b X, (G₁.split b).projection X = (M.F.dualAxes q M.nz M.perpendicular).coordinates X.val) →
    G₁.flag q = splitInduction P H K hP (M.F.real _) (M.F.split _) →
    ∃ Z : Representations.{0} (splitLevi P H), FineRestriction P H μ Z ∧
      Representations.IsSubquotient (ABPTV.inCoordinates ρP X) (G₁.series Z (parameter 1 x) q)

/-- Normalized comparison, zero-parameter commuting algebra and
Langlands image and equivalence theorems for a fine unitary line. -/
def FinePrincipalIntegrals : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (_hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (_hN : D.HasKillingNorm) (_hp : HasSignatureAction P)
  (_hc : ∀ t : ℂ ⊗[ℝ] A₀, t*t = t → t = 0 ∨ t = 1)
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  {c d : ℕ} (_hc₀ : 0 < c) (_hd : d ≤ 1)
  (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
  (M : LineAxes P hθ f)
  (y : Fin c → ℝ) (hy : ∀ i, 0 < y i) (hi : Function.Injective y),
  let q := initial hy hi
  let H := M.F.H q.val
  letI := splitLeviPresentation P H K hP (M.F.real _)
  ∀ G₁ : PlaneFlags P (splitLevi P H) (Fin c → ℂ) c,
    (∀ b, IsFlag P (rationalStabilizerRestriction P.adjoint H) (M.F.H b.val) (G₁.flag b)) →
    (∀ b X, (G₁.split b).projection X = (M.F.dualAxes q M.nz M.perpendicular).coordinates X.val) →
    G₁.flag q = splitInduction P H K hP (M.F.real _) (M.F.split _) →
    ∀ (μ : CompactType A₀) (χ : Dual ℂ D.h), D.IsHighestWeight μ χ → AtZeroProjection P D χ →
      ∀ (Z : Representations.{0} (splitLevi P H)),
      FineRestriction P H μ Z → finrank ℂ Z.V = 1 →
      ∃ C₀ : CartanEquivariant P, M.F.PrincipalFactors q K C₀ D M.n (signaturePlane P hθ f) G₁ Z

#print axioms SplitOrdinaryCorrespondence
#print axioms FinePrincipalIntegrals
end ClassicalFPP.SectionSeven
