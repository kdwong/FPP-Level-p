import AlgebraicFPP.PieriAdjointTrace
import AlgebraicFPP.PieriAdjointCoefficient

/-! The two successive tensor operations and their sign in an invariant form. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W

variable (E : I → I → Module.End ℂ X)

/-- Apply the matrix entries to the components of a compact map. -/
def entryAction (f : V →ₗ[ℂ] X) : W →ₗ[ℂ] X :=
  ∑ i, ∑ j, (E i j).comp (f.comp (b i j))

theorem entryAction_apply (f : V →ₗ[ℂ] X) (y : W) :
    entryAction b E f y = ∑ i, ∑ j, E i j (f (b i j y)) := by
  simp only [entryAction,LinearMap.sum_apply,LinearMap.comp_apply]

variable (q : PositiveForm W) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem entryAction_negative [Nontrivial V]
    (H : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (f : V →ₗ[ℂ] X)
    (hf : ∀ x y, g.form x y = H (f x) (f y))
    (ha : ∀ i j, b i j ≠ 0 → ∀ x y, H (E i j x) y = -H x (E j i y))
    (z : ℂ) (hz : 0 < z.re)
    (he : entryAction (reverseAdjoint b g q) E (entryAction b E f) = z • f) :
    ∃ y, (H (entryAction b E f y) (entryAction b E f y)).re < 0 := by
  let T := entryAction b E f
  refine g.adjacent_negative q H (Function.uncurry b)
    (fun k ↦ (E k.1 k.2).comp f) T ?_ (-z) (by rw [Complex.neg_re]; linarith) ?_
  · intro y
    rw [Fintype.sum_prod_type]
    exact entryAction_apply b E f y
  intro x
  rw [Fintype.sum_prod_type]
  have hsum : (∑ i, ∑ j, E j i (T (g.adjoint q (b i j) x))) = z • f x := by
    rw [Finset.sum_comm]
    exact (entryAction_apply (reverseAdjoint b g q) E T x).symm.trans (LinearMap.congr_fun he x)
  rw [hf,neg_mul,← smul_eq_mul,← map_smul,← hsum]
  simp only [map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  change H (E i j (f x)) (T (g.adjoint q (b i j) x)) = _
  by_cases e : b i j = 0
  · simp [e,g.adjoint_zero]
  exact ha i j e _ _

end UnitaryPieri

end ClassicalFPP
