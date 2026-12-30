import AlgebraicFPP.PositiveCompactPreimage
import Mathlib.Data.Matrix.Mul

/-! Positive compact root directions remain upper triangular after
projection to a matrix factor of a Levi subalgebra. -/

noncomputable section
open LieAlgebra Module Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

theorem compact_matrix_entry_zero {g I : Type}
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [Fintype I] [DecidableEq I] (k l : LieSubalgebra ℂ g)
    (h : LieSubalgebra ℂ k) [h.IsCartanSubalgebra] (H : h)
    (H' : l) (hH : H'.val = H.val.val)
    (f : l →ₗ⁅ℂ⁆ Matrix I I ℂ) (z : I → ℂ) (hf : f H' = diagonal z)
    (X : l) (hx : X.val ∈ (positiveRootSubalgebra h H).map k.incl)
    (i j : I) (hij : (z i).re ≤ (z j).re) :
    f X i j = 0 := by
  let U := l.toSubmodule.comap k.incl.toLinearMap
  have hU (y : k) (hy : y ∈ U) : ⁅H.val,y⁆ ∈ U := by
    change ⁅H.val.val,y.val⁆ ∈ l
    rw [← hH]
    exact l.lie_mem H'.property hy
  obtain ⟨v,hv,he⟩ := hx
  change v.val = X.val at he
  have hv' : v ∈ U := by
    change v.val ∈ l
    rw [he]
    exact X.property
  have hle : (z i - z j).re ≤ 0 := by rw [Complex.sub_re]; exact sub_nonpos.mpr hij
  obtain ⟨y,hy,h⟩ := positive_root_preimage _ H U hU _ hle v hv' hv
  let Y : l := ⟨y.val,hy⟩
  have heq : ⁅H',Y⁆ - (z i - z j) • Y = X := by
    apply Subtype.ext
    change ⁅H'.val,y.val⁆ - (z i - z j) • y.val = X.val
    rw [hH]
    exact (congrArg k.incl h).trans he
  rw [← heq,map_sub,map_smul,LieHom.map_lie,hf,Ring.lie_def,Matrix.sub_apply,Matrix.sub_apply,
    diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  ring

end ClassicalFPP
