import SharedGK.Modules.Basic
import SharedGK.Normalization.OppositeComparison
import SharedGK.LieInduction.Intersection
import SharedGK.ParabolicPairs.CompactPairs

/-! The compact comparison for a proper parabolic in the common category. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb
local notation "π" => positiveProjection Q hb
local notation "o" => opposed Q hb

local notation "b" => compactAtLevi C
local notation "s" => HarishChandraPair.CompactMap.subpair (compactMap Q ha hb) h b
local notation "a" => HarishChandraPair.Stable.intersection b q

set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 65000

/-- The restriction of the twisted inducing representation to the intersection
of the compact algebra with the opposite parabolic. -/
abbrev compactCoefficient (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (a).pair :=
  ((b).alongIntersection q).obj ((o).oppositeInflation.obj W)

/-- Induction in the compact Lie algebra, retaining the action of the compact Levi. -/
abbrev compactOpposite (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (b).pair :=
  (a).inducedSpace (compactCoefficient C W)

/-- The comparison on the compact Lie algebra before applying the derived functor. -/
def compactComparison (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    compactOpposite C W ⟶ (b).restrict.obj ((π).normalizedCoinduction.obj W) :=
  (b).intersectionInductionMap q ((o).oppositeInflation.obj W) ≫
    (b).restrict.map (oppositeComparison Q hb ((π).twist.obj W))

/-- Compact induction in the cohomological degree of the parabolic. -/
abbrev compactDerived (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (h).pair :=
  ((s).rightZuckerman Q.degree).obj (compactOpposite C W)

/-- The bottom-layer morphism in the category of the ambient compact pair. -/
def bottomLayerOnGK (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    compactDerived C W ⟶ (h).restrict.obj ((A).obj W) :=
  ((s).rightZuckerman Q.degree).map (compactComparison C W) ≫
    ((r).changeRightZuckerman h b Q.degree).inv.app ((π).normalizedCoinduction.obj W)

end ClassicalFPP.ABPTV
