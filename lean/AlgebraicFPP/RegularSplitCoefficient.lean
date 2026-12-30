import SharedGK.Modules.Basic
import AlgebraicFPP.RegularSplitScalar
import AlgebraicFPP.RegularSplitWeight
import AlgebraicFPP.Symplectic.ChamberAlignment
import AlgebraicFPP.ChamberParameter

/-! Normalization of the scalar inducing coefficient for a regular split parabolic. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 260000

set_option Elab.async false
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
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

local notation "N" => splitInduction P H K hP hr hp
local notation "p" => (N).parabolicData.parabolic
local notation "π₀" => (N).parabolicData.projection
local notation "S" => regularSplitData P H K hP hr hp C hc
local notation "T" => splitLeviTheta P H hp
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (ν : Module.Dual ℂ (splitQuotient (splitLevi P H))) (η : (OrdinaryInduction.SRV.elementCentralizer H) →ₗ⁅ℂ⁆ ℂ)
local notation "β" => splitPart (M) (T) (splitLeviTheta_fixes P H hp) η.toLinearMap

/-- Twist by the negative of the split part, retaining the full
action of the compact stabilizer. -/
def angularCoefficientCharacter : PairCharacter (M) :=
  splitLeviCharacter (M) (regular_split_abelian P H C hc)
    (regular_split_coaction P H K C hc) (-(β))

local notation "τ" => angularCoefficientCharacter P H K hp C hc η

theorem angularCoefficientCharacter_trivial : ((τ).value : B) = 1 := rfl

theorem angularCoefficientCharacter_differential (X : p) :
    (τ).differential ((π₀) X) = -(β) ((S).projection X) := rfl

variable (E : Representations.{0} (splitLevi P H))

/-- The twisted coefficient has zero infinitesimal action in the
noncompact directions of the Levi. -/
theorem angularCoefficient_noncompact
    (he : ∀ x v, E.action x v = η x • v)
    (X : Z) (hx : (θ) X.val = -X.val) (v : E.V) :
    (pairCharacterTwist (τ) E).action X v = 0 := by
  have ht : (T) X = -X := Subtype.ext hx
  have hβ : (β) ((pr) X) = η X := by
    rw [splitPart_apply, ht, map_neg]
    change (1 / 2 : ℂ) * (η X - -η X) = η X
    ring
  have hd : (τ).differential X = - (β) ((pr) X) := rfl
  rw [pairCharacterTwist_action, he, hd, hβ, ← add_smul, add_neg_cancel, zero_smul] <;> rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

set_option maxHeartbeats 880000 in
private theorem regularCoefficient_scalar_conditions
    (hE : E.IsIrreducible)
    (f : Module.Dual ℂ E.V) (hf : f ≠ 0) (he : ∀ x v, E.action x v = η x • v)
    {X : Representations.{0} P.pairCoordinates} (hi : X.IsIrreducible)
    (hχ : ∃ D : PositiveCartan (G), D.HasRealInfinitesimalCharacter X.action)
    (hsub : Representations.IsSubquotient X
      (((N).parameterFunctor ((S).character ν) P.preservesBracket).obj E)) :
    ∀ (U : p) (Y : g), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y →
      ((ν + (β)) ((S).projection U)).im = 0 ∧
      conj (η ((π₀) U) - (β) ((S).projection U)) +
        (η ((π₀) U) - (β) ((S).projection U)) = 0 := by
  have hh : C.h ≤ (p) := by
    rw [parabolic, ← hc]
    exact C.cartan_le_nonnegativeAdjoint C.positiveElement
  have hn : positiveRootSubalgebra C.h C.positiveElement ≤ (p) := by
    rw [parabolic]
    exact regular_split_positive P H hr hp C hc
  obtain ⟨D, Λ, hΛ⟩ := hχ
  obtain ⟨j⟩ := D.chamber_conjugacy C
  have hreal : C.HasRealInfinitesimalCharacter X.action :=
    ⟨j.parameter Λ, by simpa only [j.character] using hΛ⟩
  let evalReal := scalarInducingDifferential_real (N) E K.complexPoints (S) ν
  let hproj := split_projection_onto P H K hP hr hp
  let hspan := split_induction_sum P H K hP hr hp
  let evalAt := evalReal K.separating K.regular hE hproj hspan C hh hn η f hf
  have hlam := evalAt he hi hreal hsub
  intro U Y hu
  exact regular_split_scalar_conditions P H K hP hr hp C hc ν η hh hlam U
    (by rw [hu, complexificationConjugation_tmul, map_one])

private theorem split_scalar_sub_smul {V : Type} [AddCommGroup V] [Module ℂ V]
    (c₁ c₂ : ℂ) (w : V) : c₁ • w + (-c₂) • w = (c₁ - c₂) • w := by
  rw [← add_smul, sub_eq_add_neg]

private theorem angularCoefficient_action_scalar
    (he : ∀ x v, E.action x v = η x • v) (U : p) (v : E.V) :
    (pairCharacterTwist (τ) E).action ((π₀) U) v =
      (η ((π₀) U) - (β) ((S).projection U)) • v := by
  have hd := angularCoefficientCharacter_differential P H K hP hr hp C hc η U
  calc
    _ = E.action ((π₀) U) v + (τ).differential ((π₀) U) • v :=
      pairCharacterTwist_action (τ) E ((π₀) U) v
    _ = η ((π₀) U) • v + (- (β) ((S).projection U)) • v :=
      congrArg₂ (· + ·) (he ((π₀) U) v) (congrArg (fun t : ℂ ↦ t • v) hd)
    _ = _ := split_scalar_sub_smul _ _ v

/-- A real infinitesimal character at one initial subquotient
determines the real split exponent and the imaginary action of the
remaining coefficient. -/
theorem angularCoefficient_real_parameters
    (hE : E.IsIrreducible)
    (f : Module.Dual ℂ E.V) (hf : f ≠ 0) (he : ∀ x v, E.action x v = η x • v)
    {X : Representations.{0} P.pairCoordinates} (hi : X.IsIrreducible)
    (hχ : ∃ D : PositiveCartan (G), D.HasRealInfinitesimalCharacter X.action)
    (hsub : Representations.IsSubquotient X
      (((N).parameterFunctor ((S).character ν) P.preservesBracket).obj E)) :
    (∀ (U : p) (Y : g), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y →
      ((ν + (β)) ((S).projection U)).im = 0) ∧
    (∀ (U : p) (Y : g), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v : E.V,
        (pairCharacterTwist (τ) E).action ((π₀) U) v = z • v) := by
  have hs := regularCoefficient_scalar_conditions P H K hP hr hp C hc ν η E hE f hf he hi hχ hsub
  refine ⟨fun U Y hu ↦ (hs U Y hu).1, ?_⟩
  intro U Y hu
  exact ⟨η ((π₀) U) - (β) ((S).projection U), (hs U Y hu).2,
    angularCoefficient_action_scalar P H K hP hr hp C hc η E he U⟩

end ClassicalFPP.OrdinaryGrading
