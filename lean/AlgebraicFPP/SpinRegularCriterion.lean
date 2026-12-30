import AlgebraicFPP.SpinShiftedCriterion
import AlgebraicFPP.SpinLineCriterion
import AlgebraicFPP.RegularSplitCoefficient

/-! Hermitian criterion for the actual constituents of the spin line
of a regular split grading. -/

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

/-- Generic intertwining for each one-dimensional inducing module
whose differential vanishes on the split part. -/
def HasAngularExchange : Prop :=
  ∀ F : Representations.{0} (M), Module.finrank ℂ F.V = 1 →
    (∀ X : Z, (θ) X.val = -X.val → ∀ v, F.action X v = 0) →
    ∃ (h : CartanEquivariant P) (Y : g) (hy : P.theta Y = -Y)
      (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)),
      (N).HasRegularExchange F (S) h Y hy hq

variable (E : Representations.{0} (splitLevi P H)) (ν ξ : Module.Dual ℂ (splitQuotient (splitLevi P H)))
  (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g)) {c d : ℕ} {I : Finset (Fin c)}
  {μ : CompactType A} {allowed : CompactType A → Prop}

/-- For an arbitrary scalar coefficient and an initially real
infinitesimal character, only ordinary intertwining on the family
with the split character removed is needed. -/
theorem spinLineCriterion_of_regular_split (hd : d ≤ 1) (hI : I.Nonempty)
    (hex : HasAngularExchange P H K hP hr hp C hc) :
    SpinLineCriterion (N) E K (S) ν ξ hP ζ d I μ allowed := by
  intro hspan hinter hproj hζr hk hζ hE W J hs hsub ho R
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨η, f, hf, he⟩ := exists_line_differential E hE
  let β := splitPart (M) (T) (splitLeviTheta_fixes P H hp) η.toLinearMap
  let τ := angularCoefficientCharacter P H K hp C hc η
  have hχ := InducingWeight.real_character (N) E K.complexPoints (S) ν ξ K.separating K.regular
    (E.irreducible_of_line hE) hproj hspan W origin (hsub origin)
  have hsub₀ : Representations.IsSubquotient (ABPTV.inCoordinates ρP (J origin))
      (((N).parameterFunctor ((S).character ν) P.preservesBracket).obj E) := by
    simpa only [ordinaryRay, splitLine, origin, Complex.ofReal_zero, zero_smul, add_zero] using
      hsub origin
  obtain ⟨hν, hz⟩ := angularCoefficient_real_parameters P H K hP hr hp C hc ν η E (E.irreducible_of_line hE) f hf he
    ((ABPTV.inCoordinates_simple ρP (J origin)).mp (hs origin)) ⟨W.C, hχ⟩ hsub₀
  obtain ⟨h, Y, hy, hq, hex'⟩ := hex (pairCharacterTwist τ E) hE
    (angularCoefficient_noncompact P H K hp C hc η E he)
  exact OrdinarySpinRows.hermitianCriterionOnLine_of_shift (N) E K (S) ν ξ J τ rfl β
    (fun _ ↦ rfl) hP Y hy hq hinter hproj (trace_ad_of_abelian (regular_split_abelian P H C hc))
    hν ζ hζr hζ hz hex' hs hsub ho hk hE hd hI R

end ClassicalFPP.SectionSeven
