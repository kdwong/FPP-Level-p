import ClassicalFPP.DualTraceFamilies
import ClassicalFPP.ShiftedAlternantLine

/-! Polynomial matrix coefficients of the trace covariants. -/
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
open MvPolynomial ShiftedAlternant
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {σ : Type} [Fintype σ] (H : σ → g) (K : ι → g) (c : ι → ℂ)
local notation "Poly" => MvPolynomial σ ℂ

/-- The direction of the varying infinitesimal character, expressed
using the trace form. -/
def direction (x : σ → ℂ) : g := ∑ j, x j • H j

/-- The affine scalar obtained by differentiating on the inducing
line and the distinguished compact character. -/
def scalar (i : ι) : Poly :=
  C (c i) + ∑ j, C (tracePair L (H j) (D.b i)) * X j

theorem scalar_eval (x : σ → ℂ) (i : ι) :
    eval x (D.scalar H c i) = c i + tracePair L (direction H x) (D.b i) := by
  simp only [scalar,direction,map_add,map_sum,map_mul,eval_C,eval_X,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem scalar_along (x : σ → ℂ) (i : ι) :
    along x (D.scalar H c i) = Polynomial.C (c i) +
      Polynomial.C (tracePair L (direction H x) (D.b i)) * Polynomial.X := by
  simp only [scalar,direction,map_add,map_sum,map_mul,along_C,along_X,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem scalar_degree (i : ι) : (D.scalar H c i).totalDegree ≤ 1 := by
  unfold scalar
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun j _ ↦ ?_
  exact (totalDegree_mul _ _).trans (by simp)

/-- The term involving the compact Lie algebra enters as a commutator,
without an additional factor in the exponents. -/
def coefficient : ℕ → Mat → Poly :=
  Nat.rec (motive := fun _ ↦ Mat → Poly) (fun Y ↦ C Y.trace)
    (fun _ F Y ↦ ∑ i, (D.scalar H c i * F (Y * L (D.d i)) +
      F ⁅L (K i),Y * L (D.d i)⁆))

theorem coefficient_zero (Y : Mat) :
    D.coefficient H K c 0 Y = C Y.trace := rfl

theorem coefficient_succ (m : ℕ) (Y : Mat) :
    D.coefficient H K c (m+1) Y = ∑ i,
      (D.scalar H c i * D.coefficient H K c m (Y * L (D.d i)) +
      D.coefficient H K c m ⁅L (K i),Y * L (D.d i)⁆) := rfl

theorem coefficient_degree (m : ℕ) (Y : Mat) :
    (D.coefficient H K c m Y).totalDegree ≤ m := by
  induction m generalizing Y with
  | zero => rw [D.coefficient_zero,totalDegree_C]
  | succ m ih =>
    rw [D.coefficient_succ]
    refine totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (totalDegree_add _ _).trans (max_le ?_ ((ih _).trans (Nat.le_succ m)))
    refine (totalDegree_mul _ _).trans ?_
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih _) (D.scalar_degree H c i)

end DualTraceFamilies
end ClassicalFPP
