import AlgebraicFPP.CartanOppositeData
import ClassicalFPP.OrdinaryOuterRealParabolic

/-! The opposite parabolic in the ordinary induction of the selected Levi module. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)


local notation "H" => J.ordinaryGrading.val
local notation "N" => J.data.outer
local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected

theorem cartan_ordinaryGrading :
    complexificationLieEquiv P.theta (H) = -(H) := by
  rw [← G.theta_include, J.ordinaryGrading_noncompact]
  rfl

/-- The opposite ordinary parabolic, with the original Levi as
coefficient pair via the Cartan-conjugate projection. -/
def oppositeOrdinaryData : NormalizedData P.pairCoordinates J.leviPair :=
  NormalizedData.cartanOpposite (θK) (N) (H) J.cartan_ordinaryGrading
    J.outerParabolic_eq_nonnegativeAdjoint

/-- On the opposite parabolic we transport the character for the
negative parameter. The Cartan involution negates the split directions. -/
def oppositeOrdinaryCharacter (ν : Module.Dual ℂ G.splitSpace) :
    PairCharacter J.oppositeOrdinaryData.parabolicData.parabolicPair :=
  NormalizedData.cartanOppositeCharacter (θK) (N) (J.data.outerSplit.character (-ν))
    (H) J.cartan_ordinaryGrading J.outerParabolic_eq_nonnegativeAdjoint

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)

/-- Normalized induction from the opposite parabolic of this datum. -/
def oppositeOrdinaryFrom : Representations.{0} P.pairCoordinates :=
  (J.oppositeOrdinaryData.parameterFunctor (J.oppositeOrdinaryCharacter ν)
    P.preservesBracket).obj Z

/-- The Cartan twist of the negative-parameter module is the actual
ordinary induction from the opposite parabolic. -/
theorem oppositeOrdinaryFrom_iso :
    Nonempty (twisted (θK) (J.data.ordinaryFrom Z (-ν)) ≅ J.oppositeOrdinaryFrom Z ν) := by
  obtain ⟨E, _⟩ := NormalizedData.exists_cartanOpposite_iso (θK) (N)
    (J.data.outerSplit.character (-ν)) Z (H) J.cartan_ordinaryGrading
    J.outerParabolic_eq_nonnegativeAdjoint (J.data.outerSplit.compact_trivial (-ν))
  exact ⟨E⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
