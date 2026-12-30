import SharedGK.Modules.Basic
import AlgebraicFPP.RealFormExtension

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

variable {V : Type} [LieRing V] [LieAlgebra ℂ V] [LieAlgebra ℝ V] [IsScalarTower ℝ ℂ V]
  (f : g →ₗ⁅ℝ⁆ V) (s : V →ₗ⋆[ℂ] V)

/-- If the two real parts of an element lie in the image of a real
representation, the element lies in the complexified image. -/
theorem extendReal_mem (Y : V)
    (hr : ∃ x, f x = Y + s Y) (hi : ∃ x, f x = Complex.I • (Y - s Y)) :
    ∃ X, extendReal f X = Y := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hi
  refine ⟨(2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I⁻¹ ⊗ₜ[ℝ] y),?_⟩
  have hd : Y + s Y + (Y - s Y) = Y + Y := by abel
  rw [map_smul,map_add,extendReal_tmul,extendReal_tmul,one_smul,hx,hy,
    inv_smul_smul₀ Complex.I_ne_zero,hd,← two_smul ℂ,
    inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- A real matrix representation whose image contains the fixed points
in a complex subspace contains that entire subspace upon extension. -/
theorem extendReal_mem_of_fixed
    (W : Submodule ℂ V) (he : ∀ Y ∈ W, s Y = Y → ∃ x, f x = Y)
    (Y : V) (hy : Y ∈ W) (hs : s Y ∈ W) (hh : s (s Y) = Y) :
    ∃ X, extendReal f X = Y := by
  apply extendReal_mem f s
  · apply he _ (W.add_mem hy hs)
    rw [map_add,hh,add_comm]
  · apply he _ (W.smul_mem _ (W.sub_mem hy hs))
    rw [map_smulₛₗ,map_sub,hh,Complex.conj_I,neg_smul,← smul_neg,neg_sub]

theorem extendReal_lands (W : Submodule ℂ V) (hw : ∀ x, f x ∈ W)
    (X : ℂ ⊗[ℝ] g) : extendReal f X ∈ W := by
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact W.zero_mem
  | add X Y hX hY => rw [map_add]; exact W.add_mem hX hY
  | tmul z x => rw [extendReal_tmul]; exact W.smul_mem z (hw x)

end Complexification
end ClassicalFPP.ABPTV
