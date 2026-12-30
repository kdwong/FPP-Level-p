import ClassicalFPP.SectionEightOrdinaryCartan
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.PositiveGradingBorel

/-! Transport of the standard positive system into the minimal parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g

variable (hd : n = 2*r + δ) (hδ : δ ≤ 1)
local notation "Y" => T.element (ordinaryHeight (n := n))
local notation "H" => T.element (splitHeight r)
local notation "q" => C.splitParabolic hd

include hd hδ in
theorem ordinary_nonnegative (α : T.cartan.h.root) (h : 0 < (α.val (Y)).re) :
    0 ≤ (α.val (H)).re := by
  have hm : T.cartan.rootSystem.root α ∈ Set.range T.cartan.rootSystem.root := ⟨_,rfl⟩
  rw [T.root_range] at hm
  change 0 < (T.cartan.rootSystem.root α (Y)).re at h
  change 0 ≤ (T.cartan.rootSystem.root α (H)).re
  rcases hm.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he|he⟩
  · exact Fin.elim0 i
  · simp only [he,LinearMap.sub_apply,T.basis_element,Complex.sub_re,Complex.ofReal_re] at h ⊢
    have hij' : i < j := lt_of_not_ge fun hge ↦
      (not_le.mpr (sub_pos.mp h)) (ordinaryHeight_strict.antitone hge)
    exact sub_nonneg.mpr (splitHeight_antitone r n hij'.le)
  · simp only [he,LinearMap.add_apply,T.basis_element,Complex.add_re,Complex.ofReal_re]
    exact add_nonneg (splitHeight_nonneg hd hδ i) (splitHeight_nonneg hd hδ j)
  simp only [he,LinearMap.neg_apply,LinearMap.add_apply,T.basis_element,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re] at h
  linarith [ordinaryHeight_pos i,ordinaryHeight_pos j]

theorem ordinary_cartan_mem (U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤)) (hU : U (C.splitElement hd) = (H).val)
    (Z : T.ordinaryCartan.h) : U.symm Z.val ∈ q := by
  have hm := T.ordinaryCartan.cartan_le_nonnegativeAdjoint (H) Z.property
  have he := map_mem_nonnegativeAdjoint U.symm (H).val hm
  rw [← hU,U.symm_apply_apply] at he
  exact he

include hδ in
theorem ordinary_positive_mem (U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤)) (hU : U (C.splitElement hd) = (H).val)
    (Z : positiveRootSubalgebra T.ordinaryCartan.h T.ordinaryCartan.positiveElement) :
    U.symm Z.val ∈ q := by
  have hm := T.ordinaryCartan.positive_le_nonnegativeAdjoint (H)
    (T.real_root (splitHeight r)) (T.ordinary_nonnegative hd hδ) Z.property
  have he := map_mem_nonnegativeAdjoint U.symm (H).val hm
  rw [← hU,U.symm_apply_apply] at he
  exact he

end ClassicalFPP.SectionEight.DiagonalChamber
