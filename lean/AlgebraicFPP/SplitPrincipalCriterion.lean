import AlgebraicFPP.AngularOrdinaryExchange
import AlgebraicFPP.RealLineCoefficients
import AlgebraicFPP.RealStandardPairing
import AlgebraicFPP.CartanTwistGroups

/-! The Hermitian criterion on simple constituents selected by a compact
type of multiplicity one in a split principal series. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven Langlands.HarishChandra CategoryTheory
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
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (F : Representations.{0} (splitLevi P H))
  [FiniteDimensional ℂ F.V] (ν : Module.Dual ℂ (splitQuotient (splitLevi P H)))
  (X : HC.{0} ρP.pair) (δ : CompactType A)
local notation "X₀" => ABPTV.inCoordinates (P := P.pairCoordinates) ρP X
local notation "I" => ((N).parameterFunctor ((S).character ν) P.preservesBracket).obj F

/-- A compact real form pairing for a selected constituent.
The parameter need not avoid the reducibility hyperplanes. -/
theorem split_principal_pairing
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : ∀ U v, F.action U v = 0)
    (hν : ∀ (U : p) (W : g), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν ((S).projection U)).im = 0)
    (hi : Simple X) (hx : Representations.IsSubquotient (X₀) (I))
    (ho : δ.Occurs (X₀).coaction)
    (hm : CartanPair.InducingMultiplicityOne (M) (N).parabolicData.compact.coordinate F δ.action) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨h, Y, hy, hq, he⟩ := regular_split_exchange P H K hP hr hp C hc
    (split_cartan_neg_of_centralizer P H hp C hc hz) F hF
  obtain ⟨b, hb, hb', hsk⟩ := NormalizedData.exists_parabolic_form_of_imaginary_scalars F (N) K
    (fun U _ _ ↦ ⟨0, by simp, fun v ↦ by rw [hF, zero_smul]⟩)
  exact (N).compactRealFormPairing_of_split_induction F K (S) ν hP h Y hy hq
    (split_induction_tangent P H K hP hr hp) (split_projection_onto P H K hP hr hp)
    (trace_ad_of_abelian (regular_split_abelian P H C hc)) hν F.compactAdmissible_of_finite_space
    b hb hb' hsk he X hi hx δ ho hm

/-- Theorem 2.4 for every such constituent, with no restriction
on the dimension of the finite-dimensional compact coefficient. -/
theorem split_principal_hermitian_iff
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)
    (hF : ∀ U v, F.action U v = 0)
    (hν : ∀ (U : p) (W : g), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν ((S).projection U)).im = 0)
    (hi : Simple X) (hx : Representations.IsSubquotient (X₀) (I))
    (ho : δ.Occurs (X₀).coaction)
    (hm : CartanPair.InducingMultiplicityOne (M) (N).parabolicData.compact.coordinate F δ.action) :
    ABPTV.IsHermitian (P := P) ρP X ↔ ABPTV.IsIsomorphicToCartanTwist (P := P) ρP X := by
  have hb := split_principal_pairing P H K hP hr hp C hc F ν X δ hz hF hν hi hx ho hm
  exact (ABPTV.cartanTwist_iff_hermitian_of_pairing (P := P) X hP K.real_separating hi hb).symm

end ClassicalFPP.OrdinaryGrading
