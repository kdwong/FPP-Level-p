import ClassicalFPP.DualTraceFamilies
import ClassicalFPP.CharacterCyclicPairing

/-! Matrix powers with entries in the enveloping algebra, evaluated on
a module. We use the trace against a matrix as the linear argument. -/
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
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (a : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- One contraction with the inverse trace form. -/
def nextPower (T : Mat →ₗ[ℂ] Module.End ℂ V) : Mat →ₗ[ℂ] Module.End ℂ V where
  toFun X := ∑ i, a (D.b i) * T (X * L (D.d i))
  map_add' X Y := by
    simp only [Matrix.add_mul,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [Matrix.smul_mul,map_smul,Algebra.mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

/-- The trace of $X$ against the $m$-th power of the canonical matrix
$\sum_i L(d_i)\otimes a(b_i)$. -/
def power : ℕ → Mat →ₗ[ℂ] Module.End ℂ V :=
  Nat.rec (motive := fun _ ↦ Mat →ₗ[ℂ] Module.End ℂ V)
    ((Matrix.traceLinearMap J ℂ ℂ).smulRight 1) (fun _ T ↦ D.nextPower a T)

theorem power_zero (X : Mat) : D.power a 0 X = X.trace • 1 := rfl

theorem power_succ (m : ℕ) (X : Mat) :
    D.power a (m+1) X = ∑ i, a (D.b i) * D.power a m (X * L (D.d i)) := rfl

theorem power_zero_apply (X : Mat) (v : V) : D.power a 0 X v = X.trace • v := rfl

theorem power_succ_apply (m : ℕ) (X : Mat) (v : V) :
    D.power a (m+1) X v = ∑ i, a (D.b i) (D.power a m (X * L (D.d i)) v) := by
  rw [D.power_succ,LinearMap.sum_apply]
  rfl

theorem power_one (Y : g) : D.power a 1 (L Y) = a Y := by
  rw [D.power_succ]
  conv_rhs => rw [← D.recover_left Y]
  simp only [power_zero,Algebra.mul_smul_comm,mul_one,map_sum,map_smul]
  rfl

theorem power_mem (m : ℕ) (X : Mat) (v : V) :
    D.power a m X v ∈ cyclicSpace a v := by
  induction m generalizing X with
  | zero =>
    rw [D.power_zero_apply]
    exact (cyclicSpace a v).smul_mem _ (mem_cyclicSpace a v)
  | succ m ih =>
    rw [D.power_succ_apply]
    exact (cyclicSpace a v).sum_mem fun i _ ↦ action_mem_cyclicSpace a (ih _) _

/-- The covariants commute with homomorphisms of Lie modules. -/
theorem power_natural {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : g →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ Y v, f (a Y v) = b Y (f v)) (m : ℕ) (X : Mat) (v : V) :
    f (D.power a m X v) = D.power b m X (f v) := by
  induction m generalizing X with
  | zero => rw [D.power_zero_apply,D.power_zero_apply,map_smul]
  | succ m ih => simp only [D.power_succ_apply,map_sum,hf,ih]

end DualTraceFamilies
end ClassicalFPP
