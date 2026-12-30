import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanExponentialDeterminant

/-! The imaginary-parameter centralizer and determinants on sums of root spaces. -/

noncomputable section
open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups
section Centralizer
open private cartan_le_imaginaryParameterCentralizer from
  LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (ν : a →ₗ[ℝ] ℂ)

/-- A nilpotent ideal in the centralizer that acts nilpotently on the ambient algebra vanishes. -/
theorem imaginaryParameterCentralizer_ideal_eq_bot_of_isNilpotent_ad
    (V : Submodule ℝ L) (hV : V ≤ (imaginaryParameterCentralizer a ν).toSubmodule)
    (hideal : ∀ x ∈ imaginaryParameterCentralizer a ν, ∀ y ∈ V, ⁅x, y⁆ ∈ V)
    (hnil : ∀ x ∈ V, IsNilpotent (LieAlgebra.ad ℝ L x)) : V = ⊥ := by
  let W : LieSubmodule ℝ a L := {
    toSubmodule := V
    lie_mem := fun {x y} hy ↦ hideal x (cartan_le_imaginaryParameterCentralizer a ν x.property) y hy }
  have hcartan (x : a) (hx : (x : L) ∈ V) : x = 0 := by
    apply Subtype.ext
    exact IsKilling.eq_zero_of_isNilpotent_ad_of_mem_isCartanSubalgebra ℝ L a x.property (hnil x hx)
  refine le_antisymm ?_ bot_le
  change W.toSubmodule ≤ ⊥
  have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
  rw [hd, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx ↦ ?_
  change x ∈ V ∧ x ∈ rootSpace a χ at hx
  rw [Submodule.mem_bot]
  by_cases hχ : χ.IsZero
  · have hxCartan := hx.2
    rw [(Weight.coe_eq_zero_iff χ).mpr hχ, rootSpace_zero_eq] at hxCartan
    exact congrArg Subtype.val (hcartan ⟨x, hxCartan⟩ hx.1)
  by_contra hx0
  have hχH : χ (imaginaryParameterElement a ν) = 0 := by
    have he := hV hx.1
    change ⁅imaginaryParameterElement a ν, x⁆ = 0 at he
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace hx.2, smul_eq_zero] at he
    exact he.resolve_right hx0
  have hdual : (IsKilling.cartanEquivDual a).symm χ ≠ 0 := by
    intro h
    exact IsKilling.root_apply_cartanEquivDual_symm_ne_zero hχ (by rw [h, map_zero])
  have horth (y : L) (hy : y ∈ rootSpace a (-χ)) : killingForm ℝ L x y = 0 := by
    have hyc : y ∈ imaginaryParameterCentralizer a ν := by
      change ⁅imaginaryParameterElement a ν, y⁆ = 0
      rw [IsKilling.lie_eq_smul_of_mem_rootSpace hy]
      simp only [Pi.neg_apply, hχH, neg_zero, zero_smul]
    have hbr : ⁅x, y⁆ ∈ V := by
      rw [← lie_skew]
      exact V.neg_mem (hideal y hyc x hx.1)
    have hpair := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hx.2 hy
    rw [hpair] at hbr
    have hzero := hcartan (killingForm ℝ L x y • (IsKilling.cartanEquivDual a).symm χ) hbr
    exact (smul_eq_zero.mp hzero).resolve_right hdual
  have hk := mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg ℝ L a hx.2 horth
  rw [IsKilling.ker_killingForm_eq_bot] at hk
  exact hx0 hk

end Centralizer

attribute [local instance] LieRing.ofAssociativeRing finiteDimensionalGroupLieAlgebra
variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IA" => 𝓘(ℝ, A)

set_option maxHeartbeats 800000 in
/-- The adjoint determinant on the specified sum of root spaces. -/
theorem exists_det_adjoint_cartanExp_eq_exp_sum_roots
    [FiniteDimensional ℝ E] [IsKilling ℝ 𝔤]
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ρ : G →* Aˣ) (hρ : ContMDiff I IA ∞ ρ)
    (hρi : Function.Injective (LieGroups.homLieDifferential (I := I) (J := IA) ρ))
    {ι : Type*} [Fintype ι] (α : ι → a.root) (hα : Function.Injective α)
    (V : Submodule ℝ 𝔤) (hV : V = ⨆ i, (rootSpace a (α i).1).toSubmodule) (Y : a) :
    let T := (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Y : 𝔤))).toLinearMap
    ∃ h : ∀ x ∈ V, T x ∈ V,
      LinearMap.det (T.restrict h) = Real.exp (∑ i, (α i).1 Y) := by
  let T := (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Y : 𝔤))).toLinearMap
  have hscalar (i : ι) (x : 𝔤) (hx : x ∈ rootSpace a (α i).1) :
      T x = Real.exp ((α i).1 Y) • x := by
    exact lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul ρ hρ hρi Y x _
      (IsKilling.lie_eq_smul_of_mem_rootSpace hx Y)
  have hstab : V ≤ V.comap T := by
    rw [hV]
    refine iSup_le fun i x hx ↦ ?_
    change T x ∈ ⨆ j, (rootSpace a (α j).1).toSubmodule
    rw [hscalar i x hx]
    exact (le_iSup (fun j ↦ (rootSpace a (α j).1).toSubmodule) i)
      ((rootSpace a (α i).1).smul_mem _ hx)
  let h : ∀ x ∈ V, T x ∈ V := fun _ hx ↦ hstab hx
  refine ⟨h, ?_⟩
  rw [det_eq_prod_of_rootSpace_scalars a α hα V hV (T.restrict h)
    (fun i ↦ Real.exp ((α i).1 Y)) (fun i v hv ↦ Subtype.ext (hscalar i v hv))]
  exact (Real.exp_sum Finset.univ _).symm

end Langlands.RealCoveringGroups
