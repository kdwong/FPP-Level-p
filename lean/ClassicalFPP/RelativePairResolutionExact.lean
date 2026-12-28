import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.PairTensorCoefficientFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "J" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
local notation "j" => relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ
local notation "F" => Representations.tensorCoefficientComplexFunctor hB
  (relativePairComplex H P Q hP hi hB hinc hder)

/-- The actual standard resolutions and their prescribed coefficient maps
form a short complex for every coefficient short complex. -/
def relativePairArbitraryResolutionShortComplex (S : ShortComplex (Representations.{u} P)) :
    ShortComplex (ChainComplex (Representations.{u} P) ℕ) :=
  ShortComplex.mk (j S.X₁ S.f l hl h₁).hom (j S.X₂ S.g l hl h₁).hom (by
    change (F).map S.f ≫ (F).map S.g = 0
    rw [← Functor.map_comp, S.zero, Functor.map_zero])

/-- The actual standard relative projective resolutions preserve short
exact coefficient sequences, without finite-dimensional coefficient hypotheses. -/
theorem relativePairArbitraryResolutionShortComplex_shortExact
    (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact) :
    (relativePairArbitraryResolutionShortComplex H P Q hP hi hB hinc hder hQ l hl h₁ S).ShortExact := by
  change (S.map (F)).ShortExact
  exact Representations.tensorCoefficientComplexFunctor_map_shortExact hB _ S hS

end ClassicalFPP.LieCochain
