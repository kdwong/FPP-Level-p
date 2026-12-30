import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The adjoint identity for the original tensor Lie action. -/

noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [LieRingModule g M] [LieModule ℂ g M]
  [LieRingModule g E] [LieModule ℂ g E]

/-- The tensor Lie action satisfies the same adjoint identity as its two
factors, for the tensor product inner product. -/
theorem tensor_lie_adjoint (J : g → g)
    (hM : ∀ X : g, ∀ u v : M, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (hE : ∀ X : g, ∀ u v : E, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (X : g) (u v : M ⊗[ℂ] E) : ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [lie_add, inner_add_left, ha, hb]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [lie_add, inner_add_right, hc, hd]
    | tmul c d =>
      simp only [TensorProduct.LieModule.lie_tmul_right, inner_add_left,
        inner_add_right, TensorProduct.inner_tmul, hM, hE]

end ClassicalFPP
