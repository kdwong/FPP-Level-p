import ClassicalFPP.SectionFourSignDualDetection

/-! Evaluation of a compact-covariant action by the tensor product
of two linear functionals. -/

noncomputable section
open Representation Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven

variable {K L U V W F : Type} [Group K] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup F] [Module ℂ F]

def tensorAction (α : Representation ℂ K L) {μ : Representation ℂ K U}
    {ρ : Representation ℂ K V} (Δ : L →ₗ[ℂ] End ℂ V) (m : μ.IntertwiningMap ρ)
    (hc : ∀ k x u, ρ k (Δ x u) = Δ (α k x) (ρ k u)) :
    (α.tprod μ).IntertwiningMap ρ := by
  let D := TensorProduct.lift ((LinearMap.lcomp ℂ V m.toLinearMap).comp Δ)
  refine ⟨D, fun k ↦ ?_⟩
  apply TensorProduct.ext'
  intro x u
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
  change Δ (α k x) (m (μ k u)) = ρ k (Δ x (m u))
  rw [m.isIntertwining _ _ k u, hc]

/-- An intertwining map on the tensor of the two duals descends
to a test on the isotypic space of the original tensor. -/
theorem tensor_detects [FiniteDimensional ℂ L] [FiniteDimensional ℂ U]
    (α : Representation ℂ K L) (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    (T : L ⊗[ℂ] U →ₗ[ℂ] V)
    (D : (α.dual.tprod μ.dual).IntertwiningMap τ.dual)
    (f : Dual ℂ V) (a : Dual ℂ L) (b : Dual ℂ U)
    (he : ∀ x u, f (T (x ⊗ₜ[ℂ] u)) = a x * b u)
    (hn : D (a ⊗ₜ[ℂ] b) ≠ 0) :
    ∃ y : isotypic τ (α.tprod μ), f (T y) ≠ 0 := by
  let E := TensorProduct.dualDistribEquiv ℂ L U
  have eq : f.comp T = E (a ⊗ₜ[ℂ] b) := TensorProduct.ext' he
  let R : (α.tprod μ).dual.IntertwiningMap (α.dual.tprod μ.dual) :=
    E.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (by
      intro k y
      apply E.injective
      change E (E.symm _) = E ((α.dual.tprod μ.dual) k (E.symm y))
      rw [E.apply_symm_apply, dualDistribEquiv_tprod_intertwines, E.apply_symm_apply])
  apply exists_isotypic_evaluation_ne_zero_of_dual_map τ (α.tprod μ) (D.comp R) (f.comp T)
  rw [eq]
  change D (E.symm (E _)) ≠ 0
  rw [E.symm_apply_apply]
  exact hn

end ClassicalFPP.SectionSeven
