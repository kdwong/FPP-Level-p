import SharedGK.Modules.Basic
import AlgebraicFPP.AngularVariation
import AlgebraicFPP.AngularReciprocity
import AlgebraicFPP.RealHalfDensity
import ClassicalFPP.OrdinaryCartanTrace

/-! The normalization and parabolic character of the actual split principal series. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction OrdinaryInduction.Angular SectionSeven ABPTV InnerConjugacy
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)

local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g

variable (H : ℂ ⊗[ℝ] g) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "M" => splitLevi P H
local notation "pr" => (LinearMap.range (M).inclusion.toLinearMap).mkQ
local notation "a" => splitQuotient M

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H) (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

local notation "N" => splitInduction P H K hP hr hp
local notation "S" => regularSplitData P H K hP hr hp C hc
local notation "p" => (N).parabolicData.parabolic
local notation "π₀" => (N).parabolicData.projection

include hc in
/-- In the split regular case the adjoint half-trace on the
parabolic restricts to the half sum of the positive roots. -/
theorem split_halfDensity (Y : C.h) (X : p) (hx : X.val = Y.val) :
    (N).halfDensity.differential X = C.rho Y := by
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  have hc' (U : G) (hu : ⁅H,U⁆ = 0) : ⁅X.val,U⁆ = 0 := by
    let V : C.h := ⟨U,(regular_centralizer C.h hreg _).mpr hu⟩
    rw [hx]
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial Y V)
  have he := parabolic_trace_of_conjugation H C.h C.positiveElement
    (eigenvalues_real P H hr hp) (LieEquiv.refl : (G) ≃ₗ⁅ℂ⁆ (G)) hc.symm X hc' Y hx
  rw [(N).halfDensity_eq_parabolicTrace (split_projection_onto P H K hP hr hp)
    (trace_ad_of_abelian (regular_split_abelian P H C hc))]
  change (1/2 : ℂ) * LinearMap.trace ℂ (nonnegativeAdjointSubalgebra H)
    (ad ℂ (nonnegativeAdjointSubalgebra H) X) = _
  rw [he, PositiveCartan.rho, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  rfl

/-- On the actual nonnegative parabolic the normalized differential
restricts to the split parameter plus the positive half sum. -/
theorem split_parabolic_character (μ : Dual ℂ (a)) :
    ParabolicCharacter C C.positiveElement (p).incl ((N).inducingScalar ((S).character μ))
      (splitVariation P H C hc μ + C.rho) := by
  refine ⟨fun _ _ he ↦ Subtype.ext he, (N).inducingScalar_kills _, ?_, ?_, ?_⟩
  · intro Y
    let U := cartanToLevi H C hc Y
    let X : p := ⟨U.val,adjointCentralizer_le_nonnegative H U.property⟩
    refine ⟨X,rfl,?_⟩
    change (N).halfDensity.differential X + ((S).character μ).differential X = _
    have hπ : (π₀) X = U := projection_fixed P H K hP hr hp U
    have hμ := (S).differential μ X
    change ((S).character μ).differential X = μ ((pr) ((π₀) X)) at hμ
    have hμ' := hμ.trans ((congrArg (fun z ↦ μ ((pr) z)) hπ).trans
      (splitVariation_apply P H C hc μ Y).symm)
    exact (congrArg₂ (fun x y : ℂ ↦ x+y)
      (split_halfDensity P H K hP hr hp C hc Y X rfl) hμ').trans
        (add_comm (C.rho Y) (splitVariation P H C hc μ Y))
  · intro x hx
    exact ⟨⟨x, regular_split_positive P H hr hp C hc hx⟩,rfl⟩
  · intro X
    let U := (π₀) X
    have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
    let Y : C.h := ⟨U.val,(regular_centralizer C.h hreg _).mpr U.property⟩
    refine ⟨Y,?_⟩
    have ht : positiveAdjointSpace H = positive C C.positiveElement := by
      rw [← hc, positiveAdjointSpace_eq C.h C.positiveElement]
      rfl
    rw [← ht]
    exact projection_difference P H K hP hr hp X

end ClassicalFPP.OrdinaryGrading
