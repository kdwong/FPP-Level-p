import AlgebraicFPP.UnitaryInvariantExtension
import AlgebraicFPP.AdjointSplitting
import AlgebraicFPP.CentralReduction
import ClassicalFPP.MatrixTracePairing

/-! Central reduction for a block-diagonal subalgebra in the general linear Lie algebra. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

theorem tangent_compl (s : I → Bool) :
    IsCompl (tangent s) (compact s).incl.range.toSubmodule := by
  constructor
  · apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    rintro X ⟨hx,Y,rfl⟩
    rw [Submodule.mem_bot]
    ext i j
    by_cases he : s i = s j
    · exact hx i j he
    exact Y.property i j he
  apply codisjoint_iff.mpr
  apply top_unique
  intro X _
  let Y : M := Matrix.of fun i j ↦ if s i = s j then X i j else 0
  have hy : Y ∈ compact s := by
    intro i j h
    simp [Y,h]
  refine Submodule.mem_sup.mpr ⟨X - Y, ?_, Y, ⟨⟨Y,hy⟩,rfl⟩, sub_add_cancel _ _⟩
  intro i j h
  simp [Y,h]

theorem tangent_orthogonal (Y : M) (hy : Y ∈ tangent s) (X : compact s) :
    Matrix.trace (Y * X.val) = 0 := by
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [diag_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : s i = s j
  · rw [hy i j he,zero_mul]
  rw [X.property j i (Ne.symm he),mul_zero]

/-- For the unitary symmetric pair every invariant operator agrees
with a central operator modulo the relations of the compact character. -/
theorem central_modulo (s : I → Bool) (h : AdjointSplits (compact s).incl)
    (ζ : compact s → ℂ) : CentralModuloCharacter (compact s).incl ζ := by
  let L : (M) ≃ₗ⁅ℂ⁆ (M) := LieEquiv.refl
  exact central_of_extension _ _ _ (tangent_compl s)
    (matrixTracePairing L) (matrixTracePairing_nondegenerate L)
    (matrixTracePairing_invariant L) (matrixTracePairing_comm L)
    (fun Y hy X ↦ tangent_orthogonal Y hy X) (invariant_extension s) (h.character ζ)

end UnitarySection

end ClassicalFPP
