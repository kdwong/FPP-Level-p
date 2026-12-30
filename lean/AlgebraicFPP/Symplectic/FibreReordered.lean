import AlgebraicFPP.Symplectic.FibrePermutation
import AlgebraicFPP.Symplectic.FibreOrder
import AlgebraicFPP.Symplectic.FibreHeights
import Mathlib.LinearAlgebra.Basis.Basic

/-! Simultaneous choice of a matrix realization and an ordered Cartan basis. -/

noncomputable section
open Matrix LieAlgebra Module
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing


namespace Realization
variable {L K : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing K] [LieAlgebra ℂ K]
  {J : Type} [Fintype J] [DecidableEq J] {v : J → ℝ}
  (D : Realization L v) (p : K →ₗ⁅ℂ⁆ L) (b : Basis J ℂ K)
  (hb : ∀ i, D.matrix (p (b i)) = single i i 1)

include hb in
theorem cartan_matrix (x : K) :
    D.matrix (p x) = Matrix.diagonal (fun i ↦ b.repr x i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum,map_sum,← Matrix.sum_single_eq_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,map_smul,hb,Matrix.smul_single,smul_eq_mul,mul_one]

include hb in
theorem height_eq (x : K) (i : J) : D.height (p x) i = (b.repr x i).re := by
  unfold height
  rw [D.cartan_matrix p b hb,Matrix.diagonal_apply_eq]

include hb in
theorem ordered_basis (x : K) (z : J → ℝ)
    (hx : Function.Injective (fun i ↦ (b.repr x i).re)) (hz : Function.Injective z) :
    ∃ (σ : Equiv.Perm J) (θ : L ≃ₗ⁅ℂ⁆ L), FixesCenter θ ∧ (∀ i, v (σ i) = v i) ∧
      (∀ i, (D.precompose θ).matrix (p ((b.reindex σ) i)) = single i i 1) ∧
      ∀ i j, v i = v j →
        ((D.precompose θ).height (p x) i < (D.precompose θ).height (p x) j ↔ z i < z j) := by
  obtain ⟨σ,hσ,horder⟩ := match_order v (fun i ↦ (b.repr x i).re) z hx hz
  obtain ⟨θ,hθ,himages⟩ := D.permute σ hσ
  have hs (i : J) : (D.precompose θ).matrix (p ((b.reindex σ) i)) = single i i 1 := by
    rw [Basis.reindex_apply]
    change D.matrix (θ (p (b (σ.symm i)))) = single i i 1
    simpa only [σ.apply_symm_apply] using himages _ _ (hb (σ.symm i))
  refine ⟨σ,θ,hθ,hσ,hs,fun i j hij ↦ ?_⟩
  rw [(D.precompose θ).height_eq p (b.reindex σ) hs,
    (D.precompose θ).height_eq p (b.reindex σ) hs,Basis.repr_reindex_apply,Basis.repr_reindex_apply]
  have hu (k : J) : v (σ.symm k) = v k := by
    simpa only [σ.apply_symm_apply] using (hσ (σ.symm k)).symm
  simpa only [σ.apply_symm_apply] using
    horder (σ.symm i) (σ.symm j) ((hu i).trans (hij.trans (hu j).symm))

end Realization
end ClassicalFPP.PolarRestriction.Fibre
