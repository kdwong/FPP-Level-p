import AlgebraicFPP.SubquotientTransport
import AlgebraicFPP.SplitPrincipalCriterion
import AlgebraicFPP.AbelianScalarDifferential
import AlgebraicFPP.RegularSplitCoefficient
import AlgebraicFPP.ShiftedInducingLine

/-! The split principal series at a real infinitesimal character. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
set_option quotPrecheck false
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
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
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (F : Representations.{0} (splitLevi P H))
  (ν : Module.Dual ℂ (splitQuotient (splitLevi P H)))
  (X : HC.{0} ρP.pair) (δ : CompactType A)
local notation "X₀" => ABPTV.inCoordinates (P := P.pairCoordinates) ρP X
local notation "I" => ((N).parameterFunctor ((S).character ν) P.preservesBracket).obj F

/-- For an irreducible coefficient, reality is required
only for the infinitesimal character of the selected simple subquotient. -/
theorem split_principal_real_hermitian_iff
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : F.IsIrreducible)
    (hχ : ∃ D : PositiveCartan (G), D.HasRealInfinitesimalCharacter (X₀).action)
    (hi : Simple X) (hx : Representations.IsSubquotient (X₀) (I))
    (ho : δ.Occurs (X₀).coaction)
    (hm : CartanPair.InducingMultiplicityOne (M) (N).parabolicData.compact.coordinate F δ.action) :
    ABPTV.IsHermitian (P := P) ρP X ↔ ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X := by
  letI : FiniteDimensional ℂ F.V := F.finite_of_abelian_multiplicity_one hF
    (regular_split_abelian P H C hc) (regular_split_centralizes P H K C hc)
    (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom δ.action) hm
  refine (F.abelian_scalar_differential hF
    (regular_split_abelian P H C hc) (regular_split_centralizes P H K C hc)).elim fun η hη ↦ ?_
  refine hη.elim fun f hfe ↦ ?_
  have hf := hfe.1
  have he := hfe.2
  let β := splitPart (M) (splitLeviTheta P H hp) (splitLeviTheta_fixes P H hp) η.toLinearMap
  let τ := angularCoefficientCharacter P H K hp C hc η
  have hν := (angularCoefficient_real_parameters P H K hP hr hp C hc ν η F hF f hf he
    ((ABPTV.inCoordinates_simple ρP X).mp hi) hχ hx).1
  have ha : ∀ U v, (pairCharacterTwist τ F).action U v = 0 := by
    intro U
    exact angularCoefficient_noncompact P H K hp C hc η F he U
      (split_angular_action P H C hc (split_cartan_neg_of_centralizer P H hp C hc hz) U)
  have ht : ∀ U, τ.differential ((π₀) U) + ((S).character (ν + β)).differential U =
      ((S).character ν).differential U := by
    intro U
    have h := angularCoefficientCharacter_differential P H K hP hr hp C hc η U
    refine (congrArg₂ (· + ·) h ((S).differential (ν + β) U)).trans
      (Eq.trans ?_ ((S).differential ν U).symm)
    change -β ((S).projection U) + (ν ((S).projection U) + β ((S).projection U)) = _
    abel
  have hτ := angularCoefficientCharacter_trivial P H K hp C hc η
  refine ((N).parameterIso_of_shift F P.preservesBracket
    ((S).character ν) ((S).character (ν + β)) τ ((S).compact_trivial _) ((S).compact_trivial _)
      hτ ht).elim fun e ↦ ?_
  have hm' := inducingMultiplicityOne_of_trivial_compact_twist (μ := δ) (N) F τ hτ hm
  letI : FiniteDimensional ℂ (pairCharacterTwist τ F).V :=
    inferInstanceAs (FiniteDimensional ℂ F.V)
  refine split_principal_hermitian_iff P H K hP hr hp C hc
    (pairCharacterTwist τ F) (ν + β) X δ hz ha hν hi ?_ ho hm'
  exact hx.of_isos (CategoryTheory.Iso.refl _) e

/-- In the line-coefficient case reality is required only for the
infinitesimal character of the selected simple subquotient. -/
theorem scalar_split_principal_hermitian_iff
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : Module.finrank ℂ F.V = 1)
    (hχ : ∃ D : PositiveCartan (G), D.HasRealInfinitesimalCharacter (X₀).action)
    (hi : Simple X) (hx : Representations.IsSubquotient (X₀) (I))
    (ho : δ.Occurs (X₀).coaction)
    (hm : CartanPair.InducingMultiplicityOne (M) (N).parabolicData.compact.coordinate F δ.action) :
    ABPTV.IsHermitian (P := P) ρP X ↔ ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X := by
  exact split_principal_real_hermitian_iff P H K hP hr hp C hc F ν X δ hz
    (F.irreducible_of_line hF) hχ hi hx ho hm

end ClassicalFPP.OrdinaryGrading
