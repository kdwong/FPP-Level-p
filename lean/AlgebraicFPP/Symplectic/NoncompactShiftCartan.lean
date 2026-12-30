import ClassicalFPP.CompactChamberHalfSum

/-! Evaluation of the bottom-layer shift on the compact Cartan. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 850000

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData TauCeti.Comodule
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)


theorem noncompactShift_cartan (T : D.h) :
    C.noncompactShift T = 2 * Q.rhoU (C.includeCompact T) -
      ∑ α : D.h.root, if 0 < (α.1 C.compactGrading).re then α.1 T else 0 := by
  have hd := Q.determinantTrace_eq_compactRadicalTrace_add C.ambientPoints C.leviPoints (C.tangent T)
  have hi : Q.leviPair.inclusion (C.tangent T) =
      LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact T) :=
    Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
  have hdet : Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)) =
      2 * Q.rhoU (C.includeCompact T) := by
    rw [← Q.leviRhoUCharacter_restrict, ← hi]
    change Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)) =
      2 * ((1 / 2 : ℂ) * Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)))
    ring
  rw [hdet] at hd
  change 2 * Q.rhoU (C.includeCompact T) =
    Q.compactRadicalTrace C.ambientPoints C.leviPoints (C.tangent T) + C.noncompactShift T at hd
  rw [C.compactRadical_trace_cartan,Finset.sum_filter] at hd
  rw [hd,add_sub_cancel_left]

end ClassicalFPP.BottomLayerCartan
