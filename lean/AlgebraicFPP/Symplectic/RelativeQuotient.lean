import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.NormalizedRightInductionExactSequence
import ClassicalFPP.SelectedSubquotientExactSequence

/-! Right exactness of relative induction in its last nonvanishing degree. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.Representations
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RelativeNormalizedInductionData
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : RelativeNormalizedInductionData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Coind" => RationalCoinduction.lieCoinductionFunctor N.parabolic N.ambientPair
    N.parabolicPair N.ambient_bracket N.parabolic_adjoint N.parabolic_inclusion
local notation "Γ" => zuckermanFunctor (Q := N.ambientPair) hP
    N.compact.coordinate.toCoalgHom.toLinearMap

/-- In the last nonvanishing degree, relative normalized right induction
carries a quotient onto the induction of that quotient. -/
theorem rightInduction_surjective (hco : (Coind).PreservesEpimorphisms)
    {X Y : Representations.{u} L} (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (n : ℕ) (hz : ∀ Z, IsZero ((N.rightInductionFunctor hP (n+1)).obj Z)) :
    Function.Surjective (linearMap ((N.rightInductionFunctor hP n).map q)) := by
  let S := ShortComplex.mk (kernelInclusion q) q (kernelInclusion_comp q)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range S).mpr (range_kernelInclusion q))
      (mono_of_injective _ (kernelInclusion_injective q)) (epi_of_surjective q hq)
  let S' := S.map N.normalizedInflationFunctor
  have hS' : S'.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (shortComplex_exact_iff_range S').mpr ((shortComplex_exact_iff_range S).mp hS.exact)
    · letI : Mono S.f := hS.mono_f
      exact mono_of_injective S'.f (injective_of_mono S.f)
    · letI : Epi S.g := hS.epi_g
      exact epi_of_surjective S'.g (surjective_of_epi S.g)
  letI : Mono S'.f := hS'.mono_f
  letI : Epi S'.g := hS'.epi_g
  let b := RationalCoinduction.lieCoinductionAdjunction N.parabolic N.ambientPair N.parabolicPair
    N.ambient_bracket N.parabolic_adjoint N.parabolic_inclusion
  letI : (Coind).IsRightAdjoint := b.isRightAdjoint
  letI : (Coind).Additive := b.right_adjoint_additive
  letI : (Coind).PreservesEpimorphisms := hco
  letI : (Coind).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI := HasDerivedCategory.standard (Representations.{u} N.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} P)
  letI := enoughInjectives N.ambient_bracket
  letI : Epi ((N.rightInductionFunctor hP n).map q) :=
    RightDerived.rightDerived_epi_on_shortExact (Γ) (S'.map (Coind))
      (hS'.map (Coind)) n (hz S.X₁)
  exact surjective_of_epi _

end ClassicalFPP.SectionFour.RelativeNormalizedInductionData
