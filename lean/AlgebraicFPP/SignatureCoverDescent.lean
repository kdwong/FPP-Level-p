import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalProjectedAssertion
import AlgebraicFPP.InflatedRealAdjoint
import AlgebraicFPP.ConnectedCentralQuotient
import AlgebraicFPP.SignatureMatrixCover

/-! Descent from the connected compact cover carrying the orthogonal
columns to the fixed real form. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven IsotropicRescaling
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)


local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "e₀" => Basis.ofEquivFun (coords)
local notation "len" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "M₀" => orthogonalPairingMatrix (opp)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ₁" => (CoordinateConjugation.complexification A₀).tangent


open ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

include order hδ hpos in
theorem firstLevel_signature_cover (K : CompactRealization A₀)
    (hr : P.AdjointDefinedOverReal) (hn : D.HasKillingNorm)
    (hu : UnitarySummandInputs)
    {A' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
    (L : CompactRealization A') (p : Inflation A₀ A')
    (hk : ∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1)
    (hp : HasSignatureAction (p.upstairs P))
    (R' : SpinTorus (p.weights D) (e₀))
    (hg : GoodRangeIrreducibility (R := ambientPresentation (p.upstairs P) L.linearlyReductive)
      (p.upstairs P))
    (hs : HasProjectionSeries (ρP := ambientPresentation (p.upstairs P) L.linearlyReductive)
      (p.upstairs P) hθ (p.weights D) hD R') :
    FirstLevelAssertion K.linearlyReductive D J := by
  have hq := p.central_quotient K.linearlyReductive L.linearlyReductive P L hk
  refine p.firstLevelAssertion K.linearlyReductive L.linearlyReductive hq D J ?_
  exact firstLevel_orthogonal_projected (p.upstairs P) hθ (p.weights D) hD
    L.linearlyReductive order hδ hpos R' J L (p.real_adjoint K L hr) hk hn hp hu hg hs

end ClassicalFPP.SectionSix
