import AlgebraicFPP.InductionStageCoinduction
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.SelectedSubquotientExactSequence
import ClassicalFPP.RightDerivedShortExact

/-! Simple constituents of the middle term in cohomological induction. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage
variable (I : InductionStage P B)

local notation "Γ" => zuckermanFunctor (Q := I.ambientPair) R.preservesBracket
    I.compact.coordinate.toCoalgHom.toLinearMap

/-- Every simple subquotient of the middle term after induction
is a subquotient of one of the two outer terms in the same degree. -/
theorem subquotient_of_shortExact (S : ShortComplex (Representations.{0} I.parabolicPair))
    (hS : S.ShortExact) (n : ℕ) {X : Representations.{0} P}
    (hX : X.IsIrreducible) (hs : Representations.IsSubquotient X (I.induced n S.X₂)) :
    Representations.IsSubquotient X (I.induced n S.X₁) ∨
      Representations.IsSubquotient X (I.induced n S.X₃) := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  letI : I.coinduction.IsRightAdjoint := I.coinductionAdjunction.isRightAdjoint
  letI : I.coinduction.Additive := I.coinductionAdjunction.right_adjoint_additive
  letI : I.coinduction.PreservesEpimorphisms := I.coinduction_epi
  letI : I.coinduction.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI := HasDerivedCategory.standard (Representations.{0} I.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{0} P)
  letI := enoughInjectives I.ambientPresentation.preservesBracket
  letI : (Γ).IsRightAdjoint :=
    (restrictCompactZuckermanAdjunction I.compact R.preservesBracket).isRightAdjoint
  have he := RightDerived.rightDerived_exact_on_shortExact (Γ)
    (S.map I.coinduction) (hS.map I.coinduction) n
  exact Representations.IsSubquotient.of_exact hX _ he hs

end InductionStage

end ClassicalFPP
