import AlgebraicFPP.SphericalExponentCriterion
import ClassicalFPP.OrdinarySplitData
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

namespace ClassicalFPP
open SectionNine


variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]


namespace OrdinaryInduction.NormalizedData
variable (N : NormalizedData P L)
  {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a) (ξ : Module.Dual ℂ a)

local notation "D" => N.parabolicData.parabolic
local notation "Z" => Representations.trivialCoefficients L (ModuleCat.of ℂ ℂ)

/-- The principal series obtained from a continuous character of the
split Cartan and the trivial representation of the anisotropic kernel. -/
def sphericalLine : GK.{0} R.pair :=
  (N.parameterFunctor (S.character ξ) R.preservesBracket).obj (Z)

theorem sphericalLine_exponent
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (p : LieSubalgebra ℂ g) (hp : (D) = p)
    (f : g → ℂ) (hf : ∀ X : (D), N.lineExponent (Z) (LinearEquiv.refl ℂ ℂ)
      (S.character ξ) X = f X.val) :
    HasExponent N.inducingCompact p f (N.sphericalLine S ξ) :=
  N.hasExponent_of_line R.preservesBracket (S.character ξ) (Z) hspan hinter
    (S.compact_trivial ξ) (Representations.trivial_line_compact L)
    (LinearEquiv.refl ℂ ℂ) p hp f hf

end OrdinaryInduction.NormalizedData
end ClassicalFPP
