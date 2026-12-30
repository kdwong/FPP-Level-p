import AlgebraicFPP.RegularSplitConjugation
import AlgebraicFPP.RegularSplitCartan
import AlgebraicFPP.RealParabolicTrace
import AlgebraicFPP.AdjointRealDifferential
import AlgebraicFPP.ScalarInducingDifferential
import AlgebraicFPP.SplitCharacterShift
import AlgebraicFPP.RealHalfDensity

/-! Separating the angular character from the real exponent of a regular induction. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction SectionSix InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 940000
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

private theorem cancel_compact_density
    {V W L : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup L]
    [Module ℂ V] [Module ℂ W] [Module ℂ L]
    (π : V →ₗ[ℂ] L) (q : L →ₗ[ℂ] W) (tau : L →ₗ[ℂ] ℂ)
    (μ : W →ₗ[ℂ] ℂ) (δ : V →ₗ[ℂ] ℂ)
    (x y : V) (w z : L) (hx : π x = w) (hy : π y = -z)
    (hq : q z = -q w) (hd : δ x = δ y) (hr : conj (δ x) = δ x)
    (ha : tau (π y) + δ y + μ (q (π y)) = conj (tau (π x) + δ x + μ (q (π x)))) :
    -tau z + μ (q w) = conj (tau w) + conj (μ (q w)) := by
  rw [hx,hy,map_neg,map_neg,hq,neg_neg,← hd,map_add,map_add,hr] at ha
  linear_combination ha

set_option maxHeartbeats 1250000 in
/-- On a real element of the Levi, the differential of the normalized
coefficient is conjugated by the negative of the Cartan involution.
The modular half-density is real and agrees at the two arguments. -/
theorem regular_scalar_adjoint
    (hh : C.h ≤ p)
    (hlam : (scalarInducingDifferential (N) (S) ν η).comp
      (LieSubalgebra.inclusion hh).toLinearMap - C.rho ∈ C.rootSystem.rootSpan ℝ)
    (Y : Z) (hy : (σ) Y.val = Y.val) :
    -η ((T) Y) + ν ((pr) Y) = conj (η Y) + conj (ν ((pr) Y)) := by
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  let X : C.h := ⟨Y.val, (regular_centralizer C.h hreg _).mpr Y.property⟩
  let hC := regular_split_stable P H hr hp C hc
  let X' := P.adjointCartan C hC X
  let U := LieSubalgebra.inclusion hh X
  let V := LieSubalgebra.inclusion hh X'
  have hu : U.val = Y.val := rfl
  have hv : V.val = - (θ) Y.val := by
    change P.compactAdjoint Y.val = _
    rw [CartanPair.compactAdjoint, hy]
  have hπ : (π₀) U = Y := projection_fixed P H K hP hr hp Y
  have hπ' : (π₀) V = - (T) Y := by
    have hv' : V = ⟨(- (T) Y).val,
        adjointCentralizer_le_nonnegative H (- (T) Y).property⟩ := Subtype.ext hv
    rw [hv']
    exact projection_fixed P H K hP hr hp _
  have hk : (U - V).val ∈ P.k := by
    apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    change (θ) (U.val - V.val) = U.val - V.val
    rw [hu, hv, sub_neg_eq_add, map_add, parabolic_complexTheta_involutive (P := P), add_comm]
  have hd := (N).halfDensity_eq_of_compact_difference
    (split_induction_tangent P H K hP hr hp) U V hk
  have hd' := (N).halfDensity_real hP (split_projection_onto P H K hP hr hp)
    (trace_ad_of_abelian (regular_split_abelian P H C hc))
    (CartanPair.real_nonnegative H hr) U hy
  have ha := P.adjointCartan_normalized_weight C hC
    ((scalarInducingDifferential (N) (S) ν η).comp (LieSubalgebra.inclusion hh).toLinearMap)
    hlam X
  exact cancel_compact_density (π₀).toLinearMap (pr) η.toLinearMap ν
    (N).halfDensity.differential.toLinearMap U V Y ((T) Y) hπ hπ'
    (splitLeviTheta_quotient P H hp Y) hd hd' ha

/-- After moving the split part of the scalar coefficient into the
parameter, the parameter is real and the remaining coefficient has
purely imaginary differential on every real parabolic direction. -/
theorem regular_split_scalar_conditions
    (hh : C.h ≤ p)
    (hlam : (scalarInducingDifferential (N) (S) ν η).comp
      (LieSubalgebra.inclusion hh).toLinearMap - C.rho ∈ C.rootSystem.rootSpan ℝ)
    (U : p) (hU : (σ) U.val = U.val) :
    ((ν + (β)) ((S).projection U)).im = 0 ∧
      conj (η ((π₀) U) - (β) ((S).projection U)) +
        (η ((π₀) U) - (β) ((S).projection U)) = 0 := by
  let Y := (π₀) U
  have hy : (σ) Y.val = Y.val := split_projection_real P H K hP hr hp U hU
  have ha := regular_scalar_adjoint P H K hP hr hp C hc ν η hh hlam Y hy
  exact split_scalar_identities (η Y) (η ((T) Y)) (ν ((pr) Y)) 0
    (by simpa only [add_zero] using ha)

end ClassicalFPP.OrdinaryGrading
