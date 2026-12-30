import AlgebraicFPP.OrdinarySphericalExponent

noncomputable section

open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open SectionNine


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]

/-- A compact realization whose evaluation at the identity transforms
by the given infinitesimal character of the inducing parabolic. -/
def SectionNine.HasExponent (M : Subgroup R.K) (p : LieSubalgebra ℂ g) (f : g → ℂ)
    (X : GK.{0} R.pair) : Prop :=
  ∃ F : CompactInduction R M X,
    ∀ (U : p) v, F.value (X.lieAction U.val v) = f U.val * F.value v

namespace OrdinaryInduction.NormalizedData
variable (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "D" => N.parabolicData.parabolic


theorem hasExponent_of_line
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hχ : (χ.value : B) = 1)
    (hz : ∀ k v, Z.compactAction k v = v)
    (b : Z.V ≃ₗ[ℂ] ℂ) (p : LieSubalgebra ℂ g) (hp : (D) = p)
    (f : g → ℂ) (hf : ∀ X : (D), N.lineExponent Z b χ X = f X.val) :
    HasExponent N.inducingCompact p f ((N.parameterFunctor χ hP).obj Z) :=
  N.spherical_realization_of_exponent hP χ Z hspan hinter hχ hz b p hp f hf

end OrdinaryInduction.NormalizedData
end ClassicalFPP
