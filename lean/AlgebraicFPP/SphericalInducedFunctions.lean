import AlgebraicFPP.OrdinaryLineReciprocity
import AlgebraicFPP.OrdinaryFiniteFibre
import AlgebraicFPP.SphericalCompactRealization

noncomputable section

open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "D" => N.parabolicData.parabolic

local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r₀" => N.parabolicData.compact.coordinate

open SectionNine

/-- In the compact realization of a spherical ordinary induction, evaluation
at the identity has exactly the inducing exponent, including the half-density. -/
theorem spherical_compact_realization
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (b : Z.V ≃ₗ[ℂ] ℂ) :
    let X := (N.parameterFunctor χ hP).obj Z
    ∃ F : CompactInduction R N.inducingCompact X,
      F.value = b.toLinearMap.comp (ε) ∧
      ∀ (U : (D)) v, F.value (X.lieAction U.val v) =
        N.lineExponent Z b χ U * F.value v := by
  intro X
  obtain ⟨F,hF⟩ := CompactInduction.of_reciprocity (R := R) (M := N.inducingCompact)
    (X := X) (b.toLinearMap.comp (ε))
    (N.compact_line_invariant hP χ Z hχ hz b)
    (fun c ψ hψ ↦ N.unique_spherical_lift hP χ Z hspan hinter hχ hz b c ψ hψ)
  refine ⟨F,hF,?_⟩
  intro U v
  rw [hF]
  exact N.parameter_line hP Z b χ U v

end ClassicalFPP.OrdinaryInduction.NormalizedData
