import ClassicalFPP.TraceCovariantPolynomial
import ClassicalFPP.TraceCovariantLie

/-! Evaluation of the trace covariants on a compact character vector. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

namespace DualTraceFamilies
open MvPolynomial
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {σ : Type} [Fintype σ] (H : σ → g) (K : ι → g) (c : ι → ℂ)
local notation "Poly" => MvPolynomial σ ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ V) (s : V) (f : V →ₗ[ℂ] ℂ)

/-- Decompose $b_i=(b_i-K_i)+K_i$ into an inducing and a compact
direction. At the identity, the inducing direction acts by a scalar.
Commuting the compact direction to the character vector introduces
the commutator on the matrix argument. -/
theorem power_evaluation (x : σ → ℂ) (w : ι → ℂ) (hs : f s = 1)
    (hk : ∀ i, a (K i) s = w i • s)
    (hp : ∀ i v, f (a (D.b i - K i) v) =
      (c i - w i + tracePair L (direction H x) (D.b i)) * f v)
    (m : ℕ) (Y : Mat) :
    f (D.power a m Y s) = eval x (D.coefficient H K c m Y) := by
  induction m generalizing Y with
  | zero =>
    rw [D.power_zero_apply,D.coefficient_zero,map_smul,hs,smul_eq_mul,mul_one,eval_C]
  | succ m ih =>
    rw [D.power_succ_apply,D.coefficient_succ,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let Z := Y * L (D.d i)
    have he : a (D.b i) = a (D.b i - K i) + a (K i) := by rw [map_sub,sub_add_cancel]
    rw [he,LinearMap.add_apply,map_add,hp,D.power_lie_apply,hk,map_smul,
      map_add,map_smul,smul_eq_mul,ih Z,ih ⁅L (K i),Z⁆,map_add,map_mul,D.scalar_eval]
    ring

end DualTraceFamilies
end ClassicalFPP
