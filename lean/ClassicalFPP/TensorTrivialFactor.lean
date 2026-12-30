import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Analysis.Complex.Basic

/-! Removing a trivial one-dimensional factor from a family of tensor actions. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

theorem tensor_trivial_factor_equiv
    {I U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : U ⊗[ℂ] V ≃ₗ[ℂ] W) (e : U ≃ₗ[ℂ] ℂ)
    (a : I → Module.End ℂ U) (b : I → Module.End ℂ V) (c : I → Module.End ℂ W)
    (he : ∀ i u, e (a i u) = e u)
    (hF : ∀ i u v, c i (F (u ⊗ₜ[ℂ] v)) = F (a i u ⊗ₜ[ℂ] b i v)) :
    ∃ E : W ≃ₗ[ℂ] V, ∀ i w, E (c i w) = b i (E w) := by
  let G := (TensorProduct.congr e (LinearEquiv.refl ℂ V)).trans (TensorProduct.lid ℂ V)
  have ht (i : I) (t : U ⊗[ℂ] V) :
      c i (F t) = F (TensorProduct.map (a i) (b i) t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul u v => exact hF i u v
  have hg (i : I) (t : U ⊗[ℂ] V) : G (TensorProduct.map (a i) (b i) t) = b i (G t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, G, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        TensorProduct.lid_tmul, LinearEquiv.refl_apply, he, map_smul]
  refine ⟨F.symm.trans G, ?_⟩
  intro i w
  obtain ⟨t, rfl⟩ := F.surjective w
  change G (F.symm (c i (F t))) = b i (G (F.symm (F t)))
  rw [ht, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact hg i t

end ClassicalFPP
