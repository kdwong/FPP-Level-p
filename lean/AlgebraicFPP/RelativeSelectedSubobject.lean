import AlgebraicFPP.DerivedSelectedSubobject
import AlgebraicFPP.Symplectic.RelativeQuotient
import ClassicalFPP.CompactRestrictionFunctor

/-! Relative right induction on a selected subobject. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.Representations
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : RelativeNormalizedInductionData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Coind" => RationalCoinduction.lieCoinductionFunctor N.parabolic N.ambientPair
    N.parabolicPair N.ambient_bracket N.parabolic_adjoint N.parabolic_inclusion
local notation "Γ" => zuckermanFunctor (Q := N.ambientPair) hP
    N.compact.coordinate.toCoalgHom.toLinearMap

/-- A selected constituent obtained by relative induction from a
subobject occurs in induction from the whole coefficient provided it
cannot occur one degree earlier for the quotient coefficient. -/
theorem rightInduction_selected_subobject (hco : (Coind).PreservesEpimorphisms)
    {X Y : Representations.{0} L} (i : X ⟶ Y) (hi : Function.Injective (linearMap i))
    {Z : Representations.{0} P} (hZ : Z.IsIrreducible)
    (d : ℕ) (hs : Representations.IsSubquotient Z ((N.rightInductionFunctor hP d).obj X))
    (ha : ∀ V : Representations.{0} L, ∀ q : Y ⟶ V, Function.Surjective (linearMap q) →
      ∀ n : ℕ, n+1 = d → ¬ Representations.IsSubquotient Z ((N.rightInductionFunctor hP n).obj V)) :
    Representations.IsSubquotient Z ((N.rightInductionFunctor hP d).obj Y) := by
  let S := ShortComplex.mk i (cokernelProjection i) (comp_cokernelProjection i)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range S).mpr
      (ker_cokernelProjection i).symm) (mono_of_injective i hi)
      (epi_of_surjective _ (cokernelProjection_surjective i))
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
  letI := HasDerivedCategory.standard (Representations.{0} N.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{0} P)
  letI := enoughInjectives N.ambient_bracket
  letI : (Γ).IsRightAdjoint := (restrictCompactZuckermanAdjunction N.compact hP).isRightAdjoint
  exact RightDerived.selected_of_previous_absent (Γ) (S'.map (Coind))
    (hS'.map (Coind)) d hZ hs (ha S.X₃ S.g (cokernelProjection_surjective i))

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
