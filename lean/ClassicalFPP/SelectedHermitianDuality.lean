import ClassicalFPP.SelectedComparisonHermitianForm
import ClassicalFPP.SelectedReversePairing
import ClassicalFPP.RightInductionInverseFilteredCounit
import ClassicalFPP.ConnectedBottomLayerFormNormalization
import ClassicalFPP.LeviInfinitesimalParameter
import ClassicalFPP.RightInductionInducingMultiplicity
import ClassicalFPP.CompactCoordinateHomEquiv

noncomputable section

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

/-- For an inducing weight satisfying the Levi \(\lambda_a\) condition,
Hermitian duality preserves the scalar of the normalized grading action. -/
theorem normalizedHermitianDual_grading_of_leviLambdaA
    (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    («hλ» : C.IsLeviLambdaA ξ «λ»)
    (f : (restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket).V) :
    (Q.normalizedLevi (restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket)).action
        Q.gradingInLevi f =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • f := by
  let t := C.compactGrading
  obtain ⟨Y, hY⟩ := Q.imaginary_compact
  have ht : ((t : d.h) : P.k).val = Complex.I ⊗ₜ[ℝ] (Y : g₀) := by
    rw [← C.include_eq, C.grading_eq]
    exact hY
  have hrho : C.leviRhoCompact t = 0 := by
    classical
    change ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : d.h.root ↦
      0 < (α.1 d.positiveElement).re ∧ α.1 C.compactGrading = 0), α.1.toLinear) t = 0
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero]
    · simp
    · intro α hα
      exact (Finset.mem_filter.mp hα).2.2
  have hreal : conj (ξ t) = ξ t := by
    apply Complex.conj_eq_iff_im.mpr
    have h := «hλ».1.1 t Y ht
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, hrho, smul_zero, add_zero] using h
  have hconj : (γL).lie Q.gradingInLevi = -Q.gradingInLevi := by
    apply Subtype.ext
    exact Q.conjugation_grading
  obtain ⟨p, hp, hc⟩ := hχ
  obtain ⟨s, hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hc
  have hs' := C.grading_scalar_eq_of_leviHighestWeight Z τ ξ hτ hτocc s hs
  let Z' := restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket
  have hdual : Z'.action Q.gradingInLevi f = ξ t • f := by
    apply restrictedHermitianEvaluation_injective Z γL C.leviPoints Q.levi_preservesBracket
    apply LinearMap.ext
    intro v
    have ha : Z.action ((γL).lie Q.gradingInLevi) v = -(ξ t • v) := by
      rw [hconj, map_neg, LinearMap.neg_apply, hs, hs']
    rw [restrictedHermitianDual_action_apply, ha, map_neg, neg_neg,
      map_smulₛₗ, hreal, map_smul, LinearMap.smul_apply]
  refine (Q.leviDeterminantTwist_apply Z'.action Q.gradingInLevi f).trans ?_
  exact (congrArg (· + Q.determinantTrace Q.gradingInLevi • f) hdual).trans
    (add_smul _ _ _).symm

end ClassicalFPP.BottomLayerCartan
