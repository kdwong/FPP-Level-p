import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOrdinaryExchange
import AlgebraicFPP.AngularSplitDual
import AlgebraicFPP.AngularReorientation
import AlgebraicFPP.AngularStabilizerImage

/-! A principal series represents the chamber equations
for its actual compact group and infinitesimal parameter. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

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
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M


open OrdinaryInduction.Angular

variable (F : Representations.{0} (splitLevi P H))
local notation "I" μ:max => ((N).parameterFunctor ((S).character μ) P.preservesBracket).obj F
local notation "v" => splitVariation P H C hc

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

theorem represents_principal (hF : ∀ X w, F.action X w = 0) (μ : Module.Dual ℂ (a)) :
    Represents (Chamber P.pairCoordinates (u).toAlgHom F.coaction C.h ((v) μ + C.rho)
      (positive C C.positiveElement)) (I μ)
      ((N).parameterEvaluation P.preservesBracket ((S).character μ) F) := by
  let χ := (S).character μ
  have hp := split_parabolic_character P H K hP hr hp C hc μ
  exact (N).represents_chamber χ F C C.positiveElement ((v) μ + C.rho)
    ((S).compact_trivial μ) hF (stabilizer_separates P H) hp

end ClassicalFPP.OrdinaryGrading
