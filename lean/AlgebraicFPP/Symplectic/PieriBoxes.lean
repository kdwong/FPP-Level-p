import AlgebraicFPP.Symplectic.PieriRows
import AlgebraicFPP.Symplectic.PieriPoints
import ClassicalFPP.SectionFourPieriOccurrence

/-! Simple-root strings for adding or removing a single box. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix

private theorem power_kills {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : Module.End ℂ W) (v : W) (a b : ℤ)
    (h₀ : a ≤ b → L v = 0) (h₂ : L (L v) = 0) :
    (L ^ ((a - b).toNat + 1)) v = 0 := by
  cases h : (a - b).toNat with
  | zero =>
    rw [zero_add, pow_one]
    exact h₀ (by omega)
  | succ k =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h₂, map_zero]

variable {n : ℕ}

private theorem entry_zero {i j k : Fin n} (h : k ≠ i) (v : V[n]) :
    (single i j (1 : ℂ)).mulVec v k = 0 := by
  rw [single_mulVec, Function.update_of_ne h]
  rfl

private theorem mul_zero_of_entry {i j : Fin n} {v : V[n]} (h : v j = 0) :
    (single i j (1 : ℂ)).mulVec v = 0 := by
  funext k
  by_cases hk : k = i
  · subst k
    rw [single_mulVec, Function.update_self, h, mul_zero]
    rfl
  exact entry_zero hk v

theorem up_conditions (a : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (ha : Antitone (up a i)) :
    MatrixWeightRootConditions (originalCompactMatrixAction (n+1) (centralNativeCompactDefining (n+1)))
      a (up a i) (Pi.single i (1 : ℂ)) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrFun h i
    simp at he
  · intro x
    have he : ∑ k, ((up a i k - a k : ℤ) : ℂ) * x k = x i := by
      rw [Finset.sum_eq_single i]
      · simp [up]
      · intro k _ hk
        simp [up,hk]
      simp
    rw [he, differential_defining]
    funext k
    by_cases hk : k = i
    · subst k
      simp [mulVec_diagonal]
    simp [mulVec_diagonal, Pi.single_eq_of_ne hk, hk]
  intro j
  apply power_kills
  · intro h
    have hj : j.succ ≠ i := by
      intro e
      subst i
      have he := ha (show j.castSucc < j.succ from Fin.castSucc_lt_succ).le
      change up a j.succ j.succ ≤ up a j.succ j.castSucc at he
      rw [up,up,if_pos rfl,if_neg (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne] at he
      omega
    rw [differential_defining]
    exact mul_zero_of_entry (Pi.single_eq_of_ne hj _)
  rw [differential_defining, differential_defining]
  exact mul_zero_of_entry (entry_zero (j := j.succ) (ne_of_gt (show j.castSucc < j.succ from Fin.castSucc_lt_succ)) _)

theorem down_conditions (a : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (ha : Antitone (down a i)) :
    MatrixWeightRootConditions (originalCompactMatrixAction (n+1) (dualDefining (n+1)))
      a (down a i) (LinearMap.proj i) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := LinearMap.congr_fun h (Pi.single i (1 : ℂ))
    simp at he
  · intro x
    have he : ∑ k, ((down a i k - a k : ℤ) : ℂ) * x k = -x i := by
      rw [Finset.sum_eq_single i]
      · simp [down]
      · intro k _ hk
        simp [down,hk]
      simp
    rw [he]
    apply LinearMap.ext
    intro v
    rw [differential_dual, LinearMap.proj_apply, mulVec_diagonal,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, neg_mul]
  intro j
  apply power_kills
  · intro h
    have hj : i ≠ j.castSucc := by
      intro e
      subst i
      have he := ha (show j.castSucc < j.succ from Fin.castSucc_lt_succ).le
      change down a j.castSucc j.succ ≤ down a j.castSucc j.castSucc at he
      rw [down,down,if_pos rfl,if_neg (ne_of_gt (show j.castSucc < j.succ from Fin.castSucc_lt_succ))] at he
      omega
    apply LinearMap.ext
    intro v
    rw [differential_dual, LinearMap.proj_apply, entry_zero hj, neg_zero, LinearMap.zero_apply]
  apply LinearMap.ext
  intro v
  rw [differential_dual, differential_dual,
    mul_zero_of_entry (entry_zero (j := j.succ) (ne_of_gt (show j.castSucc < j.succ from Fin.castSucc_lt_succ)) v), map_zero,
    neg_zero, neg_zero, LinearMap.zero_apply]

end ClassicalFPP.UnitaryPieri
