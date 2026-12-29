import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AmbientObject
import SharedGK.BottomLayer.BottomLayerEvaluation

/-! The bottom layer in the subquotient of a derived object in the common category. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 350000
set_option autoImplicit false

namespace ABPTV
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

/-- The image of the compact map in the quotient determined by $i$ and $q$. -/
def imageInQuotient (W : GK.{0} J) {S Y : GK.{0} H}
    (i : S ⟶ (A).obj W) (q : S ⟶ Y) : Submodule ℂ Y.V :=
  ((LinearMap.range (GK.linear (bottomLayerOnGK C W))).comap (GK.linear i)).map (GK.linear q)

/-- The chosen quotient is already a morphism into the underlying object of
the given Harish–Chandra module. Its bottom-layer image agrees with the
image defined by the compact comparison. -/
theorem imageInQuotient_eq (Y : HC.{0} H) {Z : GK.{0} J}
    (S : letI := ambientPresentation P C.ambient_isLinearlyReductive
         letI := restrictedPresentation Q C.levi_isLinearlyReductive
         BottomLayerSubquotient Q Z Y) :
    imageInQuotient C Z (selectedInclusion C (X := Y) (Z := Z) S)
        (selectedQuotient C (X := Y) (Z := Z) S) =
      selectedImage C (X := Y) (Z := Z) S := by
  unfold imageInQuotient
  rw [bottomLayerOnGK_range] <;> rfl

end ABPTV
end ClassicalFPP
