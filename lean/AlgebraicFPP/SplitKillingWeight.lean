import SharedGK.Modules.Basic
import ClassicalFPP.CartanSplitSpectrum
import ClassicalFPP.InfinitesimalCharacter

noncomputable section

open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PositiveCartan
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)

/-- The Killing dual of a Cartan element on which every root is
real belongs to the real span of the roots. -/
theorem killing_weight_real (H : C.h) (h : ∀ χ : Weight ℂ C.h g, (χ H).im = 0) :
    (killingForm ℂ g H.val).comp C.h.incl.toLinearMap ∈ C.rootSystem.rootSpan ℝ := by
  have he : (killingForm ℂ g H.val).comp C.h.incl.toLinearMap =
      ∑ χ : Weight ℂ C.h g, (finrank ℂ (genWeightSpace g χ)) •
        ((χ H).re • (χ : C.h →ₗ[ℂ] ℂ)) := by
    apply LinearMap.ext
    intro X
    change traceForm ℂ C.h g H X = _
    rw [traceForm_eq_sum_finrank_nsmul_mul,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hm : ((χ H).re : ℂ) = χ H := Complex.ext rfl (h χ).symm
    rw [LinearMap.smul_apply,LinearMap.smul_apply]
    change _ = _ • (((χ H).re : ℂ) * χ X)
    rw [hm]
  rw [he]
  refine Submodule.sum_mem _ fun χ _ ↦ ?_
  apply nsmul_mem
  apply Submodule.smul_mem
  by_cases hz : χ.IsZero
  · have he : (χ : C.h →ₗ[ℂ] ℂ) = 0 := LinearMap.ext fun x ↦ congrFun hz.eq x
    rw [he]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨(⟨χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩ : C.h.root),rfl⟩

variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A g₀)

/-- In particular this holds at any real noncompact element of a
Cartan subalgebra. There is no regularity requirement on that element. -/
theorem split_killing_weight (T : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (X : g₀) (hn : (1 : ℂ) ⊗ₜ[ℝ] X ∈ P.p)
    (ht : (1 : ℂ) ⊗ₜ[ℝ] X ∈ T.h) :
    (killingForm ℂ (ℂ ⊗[ℝ] g₀) ((1 : ℂ) ⊗ₜ[ℝ] X)).comp T.h.incl.toLinearMap ∈
      T.rootSystem.rootSpan ℝ := by
  have hX : P.theta X = -X := by
    have ha := P.complexificationTheta_neg hn
    rw [complexificationLieEquiv_tmul] at ha
    have hb : (1 : ℂ) ⊗ₜ[ℝ] (P.theta X + X) = 0 := by
      rw [TensorProduct.tmul_add, ha, neg_add_cancel]
    let r := (TensorProduct.lid ℝ g₀).toLinearMap.comp (Complex.reLm.rTensor g₀)
    have hr : r ((1 : ℂ) ⊗ₜ[ℝ] (P.theta X + X)) = P.theta X + X := by
      change Complex.re 1 • (P.theta X + X) = _
      rw [Complex.one_re, one_smul]
    rw [hb, map_zero] at hr
    exact eq_neg_of_add_eq_zero_left hr.symm
  let H : T.h := ⟨_,ht⟩
  apply T.killing_weight_real H
  intro χ
  obtain ⟨v,hv,hv₀⟩ := χ.exists_ne_zero
  exact P.split_adjoint_eigenvalue_real X hX _ v hv₀
    (IsKilling.lie_eq_smul_of_mem_rootSpace hv H)

end ClassicalFPP.PositiveCartan
