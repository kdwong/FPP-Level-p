import ClassicalFPP.CompactLeviPositiveEigenspaces
import ClassicalFPP.CompactNilradicalLeviCohomology
import ClassicalFPP.BottomLayerResidualShift

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.l.comap P.k.incl
local notation "L₀" => AlgebraicGroupLieAlgebra ℂ B
local notation "LPair" => Q.compactLeviTangentPair C.ambientPoints C.leviPoints
local notation "e" => Q.compactLeviTangentLieEquiv C.ambientPoints

/-- The original differentiated compact Levi group identifies with the
intersection of the Levi algebra and the compact algebra. -/
def compactLeviLieEquiv : L₀ ≃ₗ⁅ℂ⁆ L :=
  (LieEquiv.ofBijective (LPair).inclusion
    ⟨fun _ _ h ↦ C.compactInclusion_injective (congrArg Subtype.val h),
      Q.compactLeviTangentPair_full C.ambientPoints C.leviPoints⟩).trans (e)

/-- The compact Levi Lie equivalence identifies the ambient values of the
two inclusions. -/
theorem compactLeviLieEquiv_ambient (x : L₀) :
    (((C.compactLeviLieEquiv x : L) : P.k) : 𝔤) = Q.ambientPair.inclusion x :=
  DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) x

/-- The Lie equivalence carries the original Cartan tangent map to the
compact Cartan inclusion. -/
theorem compactLeviLieEquiv_tangent (H : D.h) :
    C.compactLeviLieEquiv (C.tangent H) = C.compactCartanIntoLevi H := by
  apply Subtype.ext
  apply Subtype.ext
  rw [C.compactLeviLieEquiv_ambient, ← Q.levi_inclusion]
  exact C.tangent_eq H

/-- The compact Cartan as an actual subalgebra of the compact Levi. -/
abbrev compactCartanInLeviAlgebra (_C : BottomLayerCartan D Q) : LieSubalgebra ℂ L := D.h.comap (L).incl

/-- The original compact Cartan identifies with its realization inside the Levi. -/
def compactCartanInLeviEquiv : D.h ≃ₗ⁅ℂ⁆ (C.compactCartanInLeviAlgebra) where
  toFun H := ⟨C.compactCartanIntoLevi H, H.property⟩
  invFun H := ⟨H.val.val, H.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

end ClassicalFPP.BottomLayerCartan
