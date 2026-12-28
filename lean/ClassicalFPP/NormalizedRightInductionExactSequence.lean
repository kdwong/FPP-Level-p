import ClassicalFPP.NormalizedParabolicCoinvariantAdjunction
import ClassicalFPP.RightDerivedShortExact

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
local notation "Tw" => characterTwistFunctor Q.radicalPairCharacter
local notation "N" => Tw ⋙ Q.parabolicInflationFunctor
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

variable (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l 1 = 1)

instance rightCohomologicalInductionFunctor_preservesZeroMorphisms (n : ℕ) :
    (Q.rightCohomologicalInductionFunctor n).PreservesZeroMorphisms := by
  letI := HasDerivedCategory.standard (Representations.{u} Q.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} P.pairCoordinates)
  letI := enoughInjectives Q.ambient_preservesBracket
  change (Q.normalizedCoinductionFunctor ⋙ (Γ).rightDerived n).PreservesZeroMorphisms
  infer_instance

include hB hl h₁ in
private theorem normalizedCoinduction_shortExact (S : ShortComplex L) (hS : S.ShortExact) :
    (S.map Q.normalizedCoinductionFunctor).ShortExact := by
  let S' := S.map (N)
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (shortComplex_exact_iff_range S').mpr ((shortComplex_exact_iff_range S).mp hS.exact)
    · letI : Mono S.f := hS.mono_f
      exact mono_of_injective S'.f (injective_of_mono S.f)
    · letI : Epi S.g := hS.epi_g
      exact epi_of_surjective S'.g (surjective_of_epi S.g)
  letI : Mono S'.f := hS'.mono_f
  letI : Epi S'.g := hS'.epi_g
  letI : Q.lieCoinductionFunctor.PreservesHomology := Q.parabolicLieCoinduction_preservesHomology hB l hl h₁
  exact ShortComplex.shortExact_of_iso (S.mapNatIso Q.normalizedCoinductionAdjointComparison)
    (hS'.map Q.lieCoinductionFunctor)

include hB hl h₁ in
/-- The actual normalized right induction maps of a short exact
sequence form an exact pair at each degree. -/
theorem rightCohomologicalInduction_exact_on_shortExact (S : ShortComplex L) (hS : S.ShortExact)
    (n : ℕ) : (S.map (Q.rightCohomologicalInductionFunctor n)).Exact := by
  letI := HasDerivedCategory.standard (Representations.{u} Q.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} P.pairCoordinates)
  letI := enoughInjectives Q.ambient_preservesBracket
  exact RightDerived.rightDerived_exact_on_shortExact (Γ) (S.map Q.normalizedCoinductionFunctor)
    (Q.normalizedCoinduction_shortExact hB l hl h₁ S hS) n

include hB hl h₁ in
/-- The right induction map of a quotient is surjective if the next
degree of induction from the kernel vanishes. -/
theorem rightCohomologicalInduction_surjective_on_shortExact
    (S : ShortComplex L) (hS : S.ShortExact) (n : ℕ)
    (hz : IsZero (Q.rightCohomologicalInduction (n + 1) S.X₁)) :
    Function.Surjective (linearMap ((Q.rightCohomologicalInductionFunctor n).map S.g)) := by
  letI := HasDerivedCategory.standard (Representations.{u} Q.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} P.pairCoordinates)
  letI := enoughInjectives Q.ambient_preservesBracket
  letI : Epi ((Q.rightCohomologicalInductionFunctor n).map S.g) :=
    RightDerived.rightDerived_epi_on_shortExact (Γ) (S.map Q.normalizedCoinductionFunctor)
      (Q.normalizedCoinduction_shortExact hB l hl h₁ S hS) n hz
  exact surjective_of_epi _

end ClassicalFPP.ProperThetaStableParabolic
