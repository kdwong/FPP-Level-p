import AlgebraicFPP.SphericalInducedFunctions
import AlgebraicFPP.SphericalTrivialFibre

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

/-- A prescribed exponent may be read on any equal parabolic subalgebra.
This form applies to explicit matrix coordinates and to the intrinsic
adjoint grading. -/
theorem spherical_realization_of_exponent
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (b : Z.V ≃ₗ[ℂ] ℂ) (p : LieSubalgebra ℂ g) (hp : (D) = p)
    (f : g → ℂ) (hf : ∀ X : (D), N.lineExponent Z b χ X = f X.val) :
    let X := (N.parameterFunctor χ hP).obj Z
    ∃ F : CompactInduction R N.inducingCompact X,
      ∀ (U : p) v, F.value (X.lieAction U.val v) = f U.val * F.value v := by
  subst p
  obtain ⟨F,_,hF⟩ := N.spherical_compact_realization hP χ Z hspan hinter hχ hz b
  exact ⟨F,fun U v ↦ (hF U v).trans (congrArg (· * F.value v) (hf U))⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
