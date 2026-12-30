import AlgebraicFPP.AngularOrdinaryExchange
import AlgebraicFPP.SpinRegularCriterion
import AlgebraicFPP.SplitCartanOfCentralizer

/-! Ordinary opposite-parabolic exchange and the Hermitian
criterion on an actual split spin line. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.SectionSeven
open OrdinaryGrading Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

local notation "σ" => complexificationConjugation g

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  [ρP : P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

local notation "N" => splitInduction P H K hP hr hp
local notation "p" => (N).parabolicData.parabolic
local notation "π₀" => (N).parabolicData.projection
local notation "S" => regularSplitData P H K hP hr hp C hc
local notation "T" => splitLeviTheta P H hp
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

/-- In the split case the intertwiners in the two directions
are constructed by traversing the root hyperplanes in order. -/
theorem hasAngularExchange_of_split
    (hs : ∀ Y : C.h, (θ) Y.val = -Y.val) :
    HasAngularExchange P H K hP hr hp C hc := by
  intro F _ hF
  exact regular_split_exchange P H K hP hr hp C hc hs F
    (fun X ↦ hF X (split_angular_action P H C hc hs X))

/-- It suffices that the grading element have zero infinitesimal
stabilizer in the compact Lie algebra. -/
theorem hasAngularExchange_of_centralizer
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0) :
    HasAngularExchange P H K hP hr hp C hc := by
  exact hasAngularExchange_of_split P H K hP hr hp C hc
    (split_cartan_neg_of_centralizer P H hp C hc hz)

variable (E : Representations.{0} (splitLevi P H)) (ν ξ : Module.Dual ℂ (splitQuotient (splitLevi P H)))
  (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g)) {c d : ℕ} {I : Finset (Fin c)}
  {μ : CompactType A} {allowed : CompactType A → Prop}

/-- The pointwise criterion on the spin family with trivial
infinitesimal compact stabilizer. This version requires neither a
global Hermitian criterion nor an intertwining hypothesis. -/
theorem spinLineCriterion_of_centralizer (hd : d ≤ 1) (hI : I.Nonempty)
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0) :
    SpinLineCriterion (N) E K (S) ν ξ hP ζ d I μ allowed :=
  spinLineCriterion_of_regular_split P H K hP hr hp C hc E ν ξ ζ hd hI
    (hasAngularExchange_of_centralizer P H K hP hr hp C hc hz)

end ClassicalFPP.SectionSeven
