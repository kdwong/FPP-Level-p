import ClassicalFPP.OrdinaryInductionPositiveSystem
import ClassicalFPP.OrdinaryInductionGeometry
import ClassicalFPP.SectionFourPositiveRootTrace

/-! The ordinary half-density on the common Cartan of the chosen parabolic. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
    [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
    {C : BottomLayerCartan D Q} {α₀ : Module.Dual ℂ D.h}
    {G : CartanGeometry Q D C α₀} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer.parabolicData
local notation "U" => positiveRootSubalgebra G.cartan J.ordinaryGrading

local instance : G.cartan.IsCartanSubalgebra := G.isCartan

/-- Inclusion of the common Cartan in the chosen outer ordinary parabolic. -/
def outerCartanLift : G.cartan →ₗ⁅ℂ⁆ (N).parabolic :=
  LieSubalgebra.inclusion (G.cartan_le_ordinaryLevi.trans J.levi_le_outer)

/-- The roots of the ordinary Levi are independent of the choice of ordinary
chamber for the continuous parameter. -/
theorem ordinaryGrading_root_re_eq_zero_iff (β : G.cartan.root) :
    (β.1 J.ordinaryGrading).re = 0 ↔ (β.1 G.splitGrading).re = 0 := by
  obtain ⟨X, hX, hX₀⟩ := β.1.exists_ne_zero
  have hzero (H : G.cartan) : β.1 H = 0 ↔ X ∈ elementCentralizer H.val := by
    change β.1 H = 0 ↔ ⁅H.val, X⁆ = 0
    have hbr : ⁅H.val, X⁆ = β.1 H • X := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    rw [hbr, smul_eq_zero]
    simp [hX₀]
  have he (z : ℂ) (hz : z.im = 0) : z.re = 0 ↔ z = 0 :=
    ⟨fun h ↦ Complex.ext h hz, fun h ↦ congrArg Complex.re h⟩
  rw [he _ (J.ordinaryGrading_roots_real β), he _ (G.ordinary_roots_real β _ rfl),
    hzero J.ordinaryGrading, hzero G.splitGrading, J.ordinaryGrading_levi] <;> rfl

/-- The radical of the actual parabolic projection is its strictly positive
root subalgebra in the ambient Lie algebra. -/
theorem outer_radicalEmbedding_range : LinearMap.range (N).radicalEmbedding = (U).toSubmodule := by
  rw [(N).radical_range]
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (J.outer_kernel y).mp hy
  · intro hx
    have hp : x ∈ (N).parabolic := by
      rw [J.outer_parabolic]
      change x ∈ (nonnegativeRootSubalgebra G.cartan J.ordinaryGrading).toSubmodule
      apply (show (U).toSubmodule ≤ _ from ?_) hx
      simp only [positiveRootSubalgebra, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact iSup₂_le fun χ hχ ↦ le_iSup_of_le χ (le_iSup_of_le hχ.le le_rfl)
    exact ⟨⟨x, hp⟩, (J.outer_kernel ⟨x, hp⟩).mpr hx, rfl⟩

/-- The actual modular half-density subtracts exactly the half-sum of the
strictly positive roots of the ordinary parabolic grading. -/
theorem outer_halfDensity_cartan (H : G.cartan) :
    J.data.outer.halfDensity.differential (J.outerCartanLift H) =
      (1 / 2 : ℂ) * ∑ β ∈ Finset.univ.filter (fun β : G.cartan.root ↦
        0 < (β.1 J.ordinaryGrading).re), β.1 H := by
  let e : (N).radical.V ≃ₗ[ℂ] U :=
    (LinearEquiv.ofInjective (N).radicalEmbedding (N).radical_injective).trans
      (LinearEquiv.ofEq _ _ J.outer_radicalEmbedding_range)
  let x := J.outerCartanLift H
  let A := e.conj ((N).radical.action x)
  have hA (y : U) : (A y : g) = ⁅H.val, (y : g)⁆ := by
    have he (v : (N).radical.V) : (e v : g) = (N).radicalEmbedding v := rfl
    change (e ((N).radical.action x (e.symm y)) : g) = _
    rw [he, (N).radical_action, ← he, e.apply_symm_apply] <;> rfl
  rw [J.data.outer.halfTrace, ← LinearMap.trace_conj' ((N).radical.action x) e]
  exact congrArg ((1 / 2 : ℂ) * ·) (positiveRoot_trace_eq_sum G.cartan J.ordinaryGrading H A hA)

/-- For a refined positive system, removing the ordinary half-density
leaves only the half-sum of the newly positive roots of the Levi. -/
theorem refined_rho_sub_halfDensity (Z H₀ : G.cartan)
    (hreg : ∀ β : G.cartan.root, (β.1 H₀).re ≠ 0)
    (hs : ∀ β : G.cartan.root, 0 < (β.1 H₀).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧ 0 < (β.1 Z).re)
    (H : G.cartan) :
    (PositiveCartan.mk G.cartan H₀ hreg).rho H -
      J.data.outer.halfDensity.differential (J.outerCartanLift H) =
      (1 / 2 : ℂ) * ∑ β ∈ Finset.univ.filter (fun β : G.cartan.root ↦
        (β.1 J.ordinaryGrading).re = 0 ∧ 0 < (β.1 Z).re), β.1 H := by
  rw [J.outer_halfDensity_cartan]
  unfold PositiveCartan.rho
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, ← mul_sub]
  congr 1
  apply sub_eq_iff_eq_add.mpr
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  have h : ((PositiveCartan.mk G.cartan H₀ hreg).rootSystem.root β) H = β.1 H := rfl
  simp only [h, hs β]
  by_cases hp : 0 < (β.1 J.ordinaryGrading).re
  · have hn : (β.1 J.ordinaryGrading).re ≠ 0 := ne_of_gt hp
    simp [hp, hn]
  · simp [hp]

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
