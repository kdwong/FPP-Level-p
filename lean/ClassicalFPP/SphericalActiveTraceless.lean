import ClassicalFPP.MatrixSupportTrace

noncomputable section
open scoped Classical
open Matrix LieAlgebra
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {U : Type*} [Fintype U] [DecidableEq U]
local notation "EndU" => Matrix U U ℂ


/-- On a full matrix algebra every linear form vanishing on commutators
is a scalar multiple of the trace. -/
theorem multiple_of_trace [Nonempty U] (f : Module.Dual ℂ (EndU))
    (h : ∀ X Y : EndU, f (X * Y) = f (Y * X)) :
    ∃ c : ℂ, ∀ X, f X = Matrix.trace X * c := by
  obtain ⟨k⟩ := ‹Nonempty U›
  let c := f (Matrix.single k k 1)
  have he (i j : U) (z : ℂ) : f (Matrix.single i j z) = if i = j then z*c else 0 := by
    have a := h (Matrix.single i k z) (Matrix.single k j 1)
    rw [Matrix.single_mul_single_same,mul_one] at a
    rw [a]
    by_cases hij : i = j
    · subst j
      rw [Matrix.single_mul_single_same,one_mul,if_pos rfl]
      exact (congrArg f (show Matrix.single k k z = z • Matrix.single k k (1 : ℂ) by
        rw [Matrix.smul_single,smul_eq_mul,mul_one])).trans (map_smul f z _)
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij),map_zero,if_neg hij]
  refine ⟨c,fun X ↦ ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp [map_sum,he,Matrix.trace,Finset.sum_mul]

/-- The trace of a transported matrix is proportional to the original
trace, without any assumption on the action on the centre. -/
theorem trace_multiple [Nonempty U] (e : (EndU) →ₗ⁅ℂ⁆ (EndU)) :
    ∃ c : ℂ, ∀ X, Matrix.trace (e X) = Matrix.trace X * c := by
  apply multiple_of_trace ((Matrix.traceLinearMap U ℂ ℂ).comp e.toLinearMap)
  intro X Y
  change Matrix.trace (e (X*Y)) = Matrix.trace (e (Y*X))
  rw [← sub_eq_zero,← Matrix.trace_sub,← map_sub]
  change Matrix.trace (e ⁅X,Y⁆) = 0
  rw [e.map_lie,Ring.lie_def,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem trace_fixed_of_one [Nonempty U] (e : (EndU) →ₗ⁅ℂ⁆ (EndU)) (he : e 1 = 1) (X : EndU) :
    Matrix.trace (e X) = Matrix.trace X := by
  obtain ⟨c,hc⟩ := trace_multiple e
  have h := hc 1
  rw [he,Matrix.trace_one] at h
  have hn : (Fintype.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : c = 1 := mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)
  rw [hc,h1,mul_one]
end ClassicalFPP.SectionNine.ActiveBlock
