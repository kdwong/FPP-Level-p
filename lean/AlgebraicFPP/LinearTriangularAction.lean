import SharedGK.Modules.Basic
import AlgebraicFPP.LinearFundamentalCoordinates

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

open Langlands.RealCoveringGroups

/-- The nilradical raises the real part of each diagonal weight strictly. -/
theorem strict_upper (x : positiveRootSubalgebra C.h C.positiveElement)
    (i j : I) (h : M.level i ≤ M.level j) : M.φ x.val i j = 0 := by
  let f : g →ₗ[ℂ] ℂ :=
    { toFun := fun Y ↦ M.φ Y i j
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  have hle : (positiveRootSubalgebra C.h C.positiveElement).toSubmodule ≤ LinearMap.ker f := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    apply iSup_le
    intro μ
    apply iSup_le
    intro hμ Y hY
    change M.φ Y i j = 0
    have he := M.entry C.positiveElement Y i j
    have hl : ⁅C.positiveElement.val,Y⁆ = μ C.positiveElement • Y :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hY _
    rw [hl,map_smul,Matrix.smul_apply,smul_eq_mul] at he
    by_contra hn
    have heq := mul_right_cancel₀ hn he
    rw [heq,Complex.sub_re] at hμ
    exact h.not_gt (sub_pos.mp hμ)
  exact hle x.property

end DiagonalRepresentation
end ClassicalFPP.SectionNine
