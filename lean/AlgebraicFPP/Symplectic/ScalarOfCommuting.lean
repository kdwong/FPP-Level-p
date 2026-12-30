import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Data.Complex.Basic

/-! An eigenvalue in an irreducible module with commuting action. -/

noncomputable section
open LieAlgebra LieModule
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace ClassicalFPP.HighestVector

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- The kernel of a linear form annihilating all brackets is a Lie ideal. -/
def characterKernel (f : L →ₗ[ℂ] ℂ) (hf : ∀ X Y : L, f ⁅X,Y⁆ = 0) : LieIdeal ℂ L where
  __ := LinearMap.ker f
  lie_mem := by
    intro X Y _
    exact hf X Y

variable [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]

theorem scalar_of_commuting (X : L) (c : ℂ) (v : V) (hv : v ≠ 0)
    (hc : ⁅X,v⁆ = c • v) (h : ∀ Y : L, ∀ w : V, ⁅⁅X,Y⁆,w⁆ = 0) :
    ∀ w : V, ⁅X,w⁆ = c • w := by
  let M : LieSubmodule ℂ L V :=
    { carrier := {w | ⁅X,w⁆ = c • w}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ⁅X,x⁆ = c • x at hx
        change ⁅X,y⁆ = c • y at hy
        change ⁅X,x+y⁆ = c • (x+y)
        rw [lie_add,hx,hy,smul_add]
      smul_mem' := by
        intro t x hx
        change ⁅X,x⁆ = c • x at hx
        change ⁅X,t • x⁆ = c • (t • x)
        rw [lie_smul,hx,smul_comm t c]
      lie_mem := by
        intro Y w hw
        change ⁅X,⁅Y,w⁆⁆ = c • ⁅Y,w⁆
        rw [leibniz_lie,h Y w,zero_add,hw,lie_smul] }
  have ht : M = ⊤ := (eq_bot_or_eq_top M).resolve_left (by
    intro he
    have hm : v ∈ M := hc
    rw [he,LieSubmodule.mem_bot] at hm
    exact hv hm)
  intro w
  change w ∈ M
  rw [ht]
  exact LieSubmodule.mem_top _

end ClassicalFPP.HighestVector
