import ClassicalFPP.UnitaryBlockData
import ClassicalFPP.SectionThreeUnitaryRay

/-! The normalized rank-one operator on the two angular lines at exponent zero. -/

noncomputable section
open Matrix Filter
open scoped Topology
set_option autoImplicit false
namespace ClassicalFPP.UnitaryBlockDatum

/-- On the first determinant type the normalized sign change is one.
On the other determinant type the raising coefficients of the two
principal series are x and −x. Continuity is required only from the
positive side on that single vector. -/
structure WallReflection where
  n : ℕ
  A : ℝ → Matrix (Fin n) (Fin n) ℂ
  plus : Fin n → ℂ
  minus : Fin n → ℂ
  normalized : A 0 *ᵥ plus = plus
  inward : ∀ x : ℝ, 0 < x → A x *ᵥ ((x : ℂ) • minus) = -(x : ℂ) • minus
  continuous : ContinuousWithinAt (fun t ↦ A t *ᵥ minus) (Set.Ioi 0) 0

namespace WallReflection
variable (R : WallReflection)

/-- Cancellation is made at positive parameter before taking the limit.
In particular no division at the reducibility point is involved. -/
theorem inward_limit : R.A 0 *ᵥ R.minus = -R.minus := by
  have he : (fun x ↦ R.A x *ᵥ R.minus) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ -R.minus := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := R.inward x hx
    rw [mulVec_smul,neg_smul,← smul_neg] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne') h
  exact tendsto_nhds_unique R.continuous.tendsto (tendsto_const_nhds.congr' he.symm)

def vector (σ : UnitaryBlockShape) : Fin R.n → ℂ :=
  if σ = .parallelogramPlus then R.plus else R.minus

def eigenvalue (σ : UnitaryBlockShape) : ℂ :=
  if σ = .parallelogramPlus then 1 else -1

theorem angular (σ : UnitaryBlockShape) :
    R.A 0 *ᵥ R.vector σ = eigenvalue σ • R.vector σ := by
  unfold vector eigenvalue
  split
  · rw [one_smul,R.normalized]
  rw [neg_one_smul,R.inward_limit]

theorem reversed (b : UnitaryBlock) (hb : b.IsParallelogram) :
    eigenvalue b.shape ≠ eigenvalue b.reversed.shape := by
  rcases hb with h|h <;> norm_num [UnitaryBlock.reversed,h,eigenvalue] <;> decide

end WallReflection
end ClassicalFPP.UnitaryBlockDatum
