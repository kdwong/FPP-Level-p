import AlgebraicFPP.InvariantHalfTurn
import Mathlib.GroupTheory.Perm.Sign

/-! Symmetry of a polynomial on a diagonal section. -/
noncomputable section
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.ABPTV
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {f : Module.Dual ℂ (Sym[ℂ]^n g)} {X : g}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Suppose each transposition of the given directions is a half-turn
for some infinitesimal symmetry of a homogeneous polynomial. Its restriction
to their span is symmetric in the corresponding coordinates. -/
theorem diagonal_permutations (f : Module.Dual ℂ (Sym[ℂ]^n g)) (e : ι → g)
    (he : ∀ i j, i ≠ j → ∃ X : g, InvariantAt f X ∧
      (∀ a, ⁅X,e a + e (Equiv.swap i j a)⁆ = 0) ∧
      ∀ a, ⁅X,⁅X,e a - e (Equiv.swap i j a)⁆⁆ = -(e a - e (Equiv.swap i j a)))
    (σ : Equiv.Perm ι) (x : ι → ℂ) :
    diagonalValue f (∑ a, x (σ a) • e a) = diagonalValue f (∑ a, x a • e a) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul σ i j hij ih =>
    obtain ⟨X,hX,h₀,h₂⟩ := he i j hij
    let s := Equiv.swap i j
    refine (ih (x ∘ s)).trans ?_
    have hp : (∑ a, (x ∘ s) a • e a) = ∑ a, x a • e (s a) := by
      rw [← Equiv.sum_comp s (fun a ↦ x a • e (s a))]
      simp [s]
    rw [hp]
    apply hX.half_turn
    · rw [← Finset.sum_add_distrib,lie_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← smul_add,lie_smul,h₀,smul_zero]
    · rw [← Finset.sum_sub_distrib,lie_sum,lie_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← smul_sub,lie_smul,lie_smul,h₂,smul_neg]

end ClassicalFPP.ABPTV
