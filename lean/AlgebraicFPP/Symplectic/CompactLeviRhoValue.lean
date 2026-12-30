import ClassicalFPP.CompactChamberHalfSum

/-! Evaluation of the compact Levi half-sum by the radical trace. -/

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

theorem twice_levi_rho_value (T : D.h) (a t : ℂ) (ha : D.rho T = a)
    (ht : (∑ γ : D.h.root, if 0 < (γ.val C.compactGrading).re then γ.val T else 0) = t) :
    ((2 : ℕ) • C.leviRhoCompact) T = a + a - t := by
  have h := C.two_smul_rhoCompact_eq_levi_add_compactRadicalTrace T
  rw [C.compactRadical_trace_cartan,Finset.sum_filter,ht,LinearMap.smul_apply,ha,two_nsmul] at h
  exact eq_sub_iff_add_eq.mpr h.symm

end ClassicalFPP.BottomLayerCartan
