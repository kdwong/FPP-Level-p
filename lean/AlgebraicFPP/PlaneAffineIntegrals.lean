import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneRegularCone

/-! Restriction of normalized standard operators to an affine line of split parameters. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 145000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace PlaneFlags
variable (F : PlaneFlags P M U r)

abbrev series (η : Dual ℂ U) (a : Grade r) :=
  ((F.flag a).parameterFunctor ((F.split a).character η) P.preservesBracket).obj Z

abbrev seriesEvaluation (η : Dual ℂ U) (a : Grade r) : (F.series Z η a).V →ₗ[ℂ] Z.V :=
  (F.flag a).parameterEvaluation P.preservesBracket ((F.split a).character η) Z

def affineParameter (t : Ray) := ν + (t.val:ℂ) • ξ

variable (L : AlgebraicKnappSteinFamily (F.series Z))

/-- Composition after evaluation at the given character. -/
def onLine : AlgebraicKnappSteinFamily (F.member Z ν ξ) where
  regular t := L.regular (affineParameter ν ξ t)
  operator t := L.operator (affineParameter ν ξ t)
  diagonal t := L.diagonal (affineParameter ν ξ t)
  identity t := L.identity (affineParameter ν ξ t)
  cocycle t := L.cocycle (affineParameter ν ξ t)

#print axioms onLine
end PlaneFlags
end ClassicalFPP.SectionSeven
