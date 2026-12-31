import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitProjection
import AlgebraicFPP.RegularSplitData

/-! Coordinate functionals on a split Cartan and restriction to the split quotient. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u


namespace IsFlag
variable {H : ℂ ⊗[ℝ] g} {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {L : GKCoordinates B W} [pL : L.Presentation] {F : NormalizedData P.pairCoordinates L}
    (D : IsFlag P u H F)
local notation "κ" => killingForm ℂ (G)
local notation "q" => F.parabolicData.parabolic
local notation "π" => F.parabolicData.projection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (E : DualAxes P u W ι)

theorem DualAxes.compact (X : P.k) : E.coordinates X.val = 0 := by
  funext i
  exact (LieModule.traceForm_comm ℂ (G) (G) (E.dual i) X.val).trans
    (P.compact_noncompact_killingForm X ⟨_,E.noncompact i⟩)

theorem DualAxes.bracket (Z : W) (X : G) : E.coordinates ⁅Z.val,X⁆ = 0 := by
  funext i
  change κ (E.dual i) ⁅Z.val,X⁆ = 0
  have he : κ ⁅E.dual i,Z.val⁆ X = κ (E.dual i) ⁅Z.val,X⁆ :=
    LieModule.traceForm_apply_lie_apply ℂ (G) (G) _ _ _
  rw [← he, E.central i Z.val Z.property,map_zero,LinearMap.zero_apply]

end IsFlag
end ClassicalFPP.OrdinaryGrading
