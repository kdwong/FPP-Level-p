import AlgebraicFPP.SplitLineConstituent
import AlgebraicFPP.OrdinaryLineMotion
import AlgebraicFPP.RegularExchange
import AlgebraicFPP.CartanTwistedSimple

/-! Comparison at opposite parameters by specialization from a complex line. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀)

local notation "Uneg" => J.data.ordinaryFrom Z (-ν)
local notation "S" => J.data.ordinaryFrom Z ν
local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected

/-- A line through the chosen parameter on which the ordinary module
and the Cartan twist at the opposite parameter are isomorphic at
infinitely many points. The base parameter may be singular. -/
def HasRegularOppositeLine : Prop :=
  ∃ z : Module.Dual ℂ G.splitSpace, Set.Infinite {t : ℂ |
    Nonempty (J.data.ordinaryFrom Z (ν + t • z) ≅
      twisted (θK) (J.data.ordinaryFrom Z (-ν + t • (-z))))}

include K in
/-- The constituent singled out by the compact type occurs in the
twisted ordinary induction at the opposite split parameter. -/
theorem subquotient_twisted_opposite_of_regular_line
    (X : Representations.{0} P.pairCoordinates) (hs : X.IsIrreducible)
    (hx : Representations.IsSubquotient X (S))
    (δ : CompactType A₀) (ho : δ.Occurs X.coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (hline : J.HasRegularOppositeLine Z ν) :
    Representations.IsSubquotient X (twisted (θK) (Uneg)) :=
  (J.data.outer).twisted_subquotient_of_regular_comparison Z K J.data.outerSplit ν (θK)
    J.outerParabolic_sup_compact J.outer_tangent_intersection X hs hx δ ho hm hline

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
