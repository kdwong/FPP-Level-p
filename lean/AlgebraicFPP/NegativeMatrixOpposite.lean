import AlgebraicFPP.NegativeMatrixEntries

/-! The strictly negative matrix entries form the opposite nilradical. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace NegativeMatrixEntries
open Matrix
variable {ι g : Type} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (ρ : g ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ) (a : ι → ℝ)

theorem mem_negative (x : g) :
    x ∈ (insert ρ a).range ↔ ∀ i j, a j ≤ a i → ρ x i j = 0 := by
  constructor
  · rintro ⟨v,rfl⟩ i j h
    rw [insert_apply,dif_neg (not_lt.mpr h)]
  intro h
  refine ⟨project ρ a x,(show Function.Injective ρ from ρ.injective) ?_⟩
  ext i j
  rw [insert_apply]
  split
  · rfl
  next he => exact (h i j (le_of_not_gt he)).symm

/-- The bracket of a nonpositive and a negative matrix has
strictly negative support. -/
theorem bracket_negative {x y : g} (hx : ∀ i j, a j < a i → ρ x i j = 0)
    (hy : y ∈ (insert ρ a).range) : ⁅x,y⁆ ∈ (insert ρ a).range := by
  rw [mem_negative] at hy ⊢
  intro i j h
  rw [ρ.map_lie,Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have e : ρ x i k * ρ y k j = 0 := by
    rcases lt_or_ge (a k) (a i) with hk|hk
    · rw [hx i k hk,zero_mul]
    rw [hy k j (h.trans hk),mul_zero]
  rw [e,zero_sub,neg_eq_zero]
  rcases lt_or_ge (a j) (a k) with hk|hk
  · rw [hx k j hk,mul_zero]
  rw [hy i k (hk.trans h),zero_mul]

def opposite : LieSubalgebra ℂ g where
  toSubmodule := (insert ρ a).range
  lie_mem' := fun {x y} hx hy ↦ bracket_negative ρ a
    (fun i j h ↦ (mem_negative ρ a x).mp hx i j h.le) hy

theorem opposite_compl (p : LieSubalgebra ℂ g)
    (hp : ∀ x, x ∈ p ↔ ∀ i j, a i < a j → ρ x i j = 0) :
    IsCompl p.toSubmodule (opposite ρ a).toSubmodule :=
  (complementary ρ a p.toSubmodule hp).symm

theorem normalizes_opposite (l : LieSubalgebra ℂ g)
    (hl : ∀ x ∈ l, ∀ i j, a i ≠ a j → ρ x i j = 0)
    (x : l) (y : opposite ρ a) : ⁅(x : g),(y : g)⁆ ∈ opposite ρ a :=
  bracket_negative ρ a (fun i j h ↦ hl _ x.property i j h.ne.symm) y.property

end NegativeMatrixEntries

end ClassicalFPP
