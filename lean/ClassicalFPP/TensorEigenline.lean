import SharedGK.Modules.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Tensoring a prescribed eigenspace line with an arbitrary vector space. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

/-- If the eigenspace in the first factor is a prescribed line, every
tensor with that eigenvalue has its first factor on that line. -/
theorem tensor_eigenline_of_eigenspace
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (T : Module.End K V) (a : K) (v : V)
    (hline : T.eigenspace a = K ∙ v) (t : V ⊗[K] W)
    (ht : TensorProduct.map T LinearMap.id t = a • t) :
    ∃ w : W, t = v ⊗ₜ[K] w := by
  letI : Module.Free K W := Module.Free.of_divisionRing K W
  letI : Module.Flat K W := Module.Flat.of_free
  let L := LinearMap.toSpanSingleton K V v
  have he : Function.Exact L (T - a • (1 : Module.End K V)) := by
    apply LinearMap.exact_iff.mpr
    rw [← Module.End.eigenspace_def, hline, LinearMap.range_toSpanSingleton]
  have hex := Module.Flat.rTensor_exact W he
  have hk : t ∈ LinearMap.ker ((T - a • (1 : Module.End K V)).rTensor W) := by
    change ((T - a • (1 : Module.End K V)).rTensor W) t = 0
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul]
    rw [show (1 : Module.End K V) = LinearMap.id from rfl, LinearMap.rTensor_id]
    change TensorProduct.map T LinearMap.id t - a • t = 0
    exact sub_eq_zero.mpr ht
  have hr : t ∈ LinearMap.range (L.rTensor W) := hex.linearMap_ker_eq ▸ hk
  obtain ⟨u, hu⟩ := hr
  refine ⟨TensorProduct.lid K W u, hu.symm.trans ?_⟩
  have hm : L.rTensor W = (TensorProduct.mk K V W v).comp (TensorProduct.lid K W).toLinearMap := by
    apply TensorProduct.ext'
    intro c w
    simp [L, LinearMap.toSpanSingleton, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  exact LinearMap.congr_fun hm u

end ClassicalFPP
