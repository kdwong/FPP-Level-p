import ClassicalFPP.ClassicalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

private theorem trace_ad_kReal (x : P.kReal) :
    LinearMap.trace ℝ P.kReal (LieAlgebra.ad ℝ P.kReal x) = 0 := by
  let B := (killingForm ℝ g₀).restrict P.kReal.toSubmodule
  have hsymm : B.IsSymm := ⟨fun y z ↦ LieModule.traceForm_comm ℝ g₀ g₀ y z⟩
  have hB : B.Nondegenerate := hsymm.isRefl.nondegenerate_iff_separatingLeft.mpr (by
    intro y hy
    by_contra hne
    have hy₀ : (y : g₀) ≠ 0 := fun hy₀ ↦ hne (Subtype.ext hy₀)
    have hneg : B y y < 0 := P.isCartan.killingForm_neg y.property hy₀
    exact (ne_of_lt hneg) (hy y))
  apply trace_eq_zero_of_bilinForm_skew B hB
  intro y z
  exact LieModule.traceForm_apply_lie_apply' ℝ g₀ g₀ (x : g₀) y z

/-- The adjoint action on the compact algebra of a Cartan pair has zero trace. -/
theorem trace_ad_k (x : P.k) : LinearMap.trace ℂ P.k (LieAlgebra.ad ℂ P.k x) = 0 := by
  let L := P.kReal
  let E := ℂ ⊗[ℝ] L
  let f := complexificationLieHom P.kReal.incl
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) P.kReal.incl.toLinearMap Subtype.val_injective
  let e : E ≃ₗ⁅ℂ⁆ P.k := LieEquiv.ofInjective f hf
  have h (y : E) : LinearMap.trace ℂ E (LieAlgebra.ad ℂ E y) = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
    | tmul c y =>
      have hc : c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have he : LieAlgebra.ad ℂ E ((1 : ℂ) ⊗ₜ[ℝ] y) =
          (LieAlgebra.ad ℝ L y).baseChange ℂ := LieModule.toEnd_baseChange ℝ ℂ L L y
      rw [hc, map_smul, map_smul, he, LinearMap.trace_baseChange, P.trace_ad_kReal y, map_zero, smul_zero]
  have he := h (e.symm x)
  rw [← LinearMap.trace_conj' _ e.toLinearEquiv, LieAlgebra.conj_ad_apply, e.apply_symm_apply] at he
  exact he

end ClassicalFPP.CartanPair
