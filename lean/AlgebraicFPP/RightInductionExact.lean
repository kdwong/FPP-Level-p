import ClassicalFPP.NormalizedRightInductionExactSequence
import AlgebraicFPP.RightDerivedInclusion
import AlgebraicFPP.LeftGoodConcentration

/-! Exactness of normalized right induction at the middle degree. -/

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

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

section Ordinary
variable (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l 1 = 1)

include hB hl h₁ in
/-- The determinant twist and inflation preserve the underlying linear
maps. Ordinary rational parabolic coinduction is exact. -/
theorem normalizedCoinduction_preserves_shortExact (S : ShortComplex L) (hS : S.ShortExact) :
    (S.map Q.normalizedCoinductionFunctor).ShortExact := by
  let S' := S.map (N)
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (shortComplex_exact_iff_range S').mpr ((shortComplex_exact_iff_range S).mp hS.exact)
    · let : Mono S.f := hS.mono_f
      exact mono_of_injective S'.f (injective_of_mono S.f)
    · let : Epi S.g := hS.epi_g
      exact epi_of_surjective S'.g (surjective_of_epi S.g)
  let : Mono S'.f := hS'.mono_f
  let : Epi S'.g := hS'.epi_g
  let : Q.lieCoinductionFunctor.PreservesHomology := Q.parabolicLieCoinduction_preservesHomology hB l hl h₁
  exact ShortComplex.shortExact_of_iso (S.mapNatIso Q.normalizedCoinductionAdjointComparison)
    (hS'.map Q.lieCoinductionFunctor)

include hB hl h₁ in
/-- The morphism induced by an inclusion is monic when the preceding
cohomology of its quotient vanishes. This includes degree zero. -/
theorem rightCohomologicalInduction_mono_of_quotient_vanishing
    (Y : ShortComplex L) (hY : Y.ShortExact) (n : ℕ)
    (hz : ∀ j : ℕ, j + 1 = n → IsZero (Q.rightCohomologicalInduction j Y.X₃)) :
    Mono ((Q.rightCohomologicalInductionFunctor n).map Y.f) := by
  let := HasDerivedCategory.standard (Representations.{u} Q.ambientPair)
  let := HasDerivedCategory.standard (Representations.{u} P.pairCoordinates)
  let := enoughInjectives Q.ambient_preservesBracket
  exact RightDerived.rightDerived_mono_on_shortExact (Γ) (Y.map Q.normalizedCoinductionFunctor)
    (Q.normalizedCoinduction_preserves_shortExact hB l hl h₁ Y hY) n hz

end Ordinary

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))


include hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- Below and at the middle degree it suffices for injectivity that
the quotient have a weakly good infinitesimal character. -/
theorem rightCohomologicalInduction_mono_of_weaklyGood_quotient
    (Y : ShortComplex L) (hY : Y.ShortExact)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Y.X₃ lam) (n : ℕ) (hn : n ≤ Q.degree) :
    Mono ((Q.rightCohomologicalInductionFunctor n).map Y.f) := by
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have h₁ := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  apply Q.rightCohomologicalInduction_mono_of_quotient_vanishing hB l hl h₁ Y hY n
  intro j hj
  let k := 2 * Q.degree - j
  have hk : Q.degree < k := by dsimp only [k]; omega
  have hkj : k + j = 2 * Q.degree := by dsimp only [k]; omega
  exact (Q.normalized_complementary_isZero_iff_of_character D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Y.X₃ lam hgood hχ k j hkj).mp
    (Q.leftCohomologicalInduction_isZero_above_degree D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Y.X₃ k hk)

include hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- Exactness in the middle degree holds for any short exact sequence
with finite compact multiplicities on the kernel and weakly good quotient.
The middle term
need not possess an infinitesimal character. -/
theorem rightCohomologicalInduction_middle_shortExact_of_finiteMultiplicity
    (hreal : P.AdjointDefinedOverReal) (Y : ShortComplex L) (hY : Y.ShortExact)
    (h₁ : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (c : TauCeti.Comodule ℂ B V), letI := c; letI := Y.X₁.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V Y.X₁.V))
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Y.X₃ lam) :
    (Y.map (Q.rightCohomologicalInductionFunctor Q.degree)).ShortExact := by
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  have hu := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  have hz := Q.rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity
    hreal hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Y.X₁ h₁ (Q.degree + 1) (Nat.lt_succ_self _)
  refine ShortComplex.ShortExact.mk'
    (Q.rightCohomologicalInduction_exact_on_shortExact hB l hl hu Y hY Q.degree)
    (Q.rightCohomologicalInduction_mono_of_weaklyGood_quotient D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ Y hY lam hgood hχ Q.degree le_rfl) ?_
  exact epi_of_surjective _
    (Q.rightCohomologicalInduction_surjective_on_shortExact hB l hl hu Y hY Q.degree hz)

include hC hB D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- Exactness in the middle degree holds for any short exact sequence
with Harish-Chandra kernel and weakly good quotient. The middle term
need not possess an infinitesimal character. -/
theorem rightCohomologicalInduction_middle_shortExact
    (hreal : P.AdjointDefinedOverReal) (Y : ShortComplex L) (hY : Y.ShortExact)
    (h₁ : Y.X₁.IsHarishChandra)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Y.X₃ lam) :
    (Y.map (Q.rightCohomologicalInductionFunctor Q.degree)).ShortExact := by
  refine Q.rightCohomologicalInduction_middle_shortExact_of_finiteMultiplicity
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ hreal Y hY ?_ lam hgood hχ
  intro V _ _ _ c
  exact Y.X₁.finite_compactHom h₁ V c

end ClassicalFPP.ProperThetaStableParabolic
