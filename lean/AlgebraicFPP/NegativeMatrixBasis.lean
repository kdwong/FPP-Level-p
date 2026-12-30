import AlgebraicFPP.NegativeMatrixEntries

/-! A homogeneous basis of the opposite radical of a matrix parabolic. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2650
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace NegativeMatrixEntries
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι g : Type} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (ρ : g ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ) (a : ι → ℝ)

def basis : Module.Basis (Slot a) ℂ (insert ρ a).range :=
  (Pi.basisFun ℂ (Slot a)).map (LinearEquiv.ofInjective (insert ρ a) (left ρ a).injective)

theorem entry (u : Slot a) (i j : ι) :
    ρ ((basis ρ a u : (insert ρ a).range) : g) i j =
      if h : a i < a j then (Pi.basisFun ℂ (Slot a) u) ⟨(i,j),h⟩ else 0 := by
  rw [basis,Module.Basis.map_apply]
  exact insert_apply ρ a _ i j

/-- A nonzero entry of the basis vector has row and column prescribed by
its index. The commutator with the grading therefore acts by the difference. -/
theorem eigen (H : g) (hH : ρ H = diagonal (fun i ↦ (a i : ℂ))) (u : Slot a) :
    ⁅H,(basis ρ a u : g)⁆ =
      ((a u.val.1 : ℂ) - (a u.val.2 : ℂ)) • (basis ρ a u : g) := by
  apply (show Function.Injective ρ from ρ.injective)
  rw [ρ.map_lie,hH,map_smul,Ring.lie_def]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    entry ρ a u i j]
  split
  next h =>
    by_cases e : (⟨(i,j),h⟩ : Slot a) = u
    · subst u
      dsimp only
      ring
    · rw [Pi.basisFun_apply,Pi.single_eq_of_ne e]
      ring
  next => ring

end NegativeMatrixEntries

end ClassicalFPP
