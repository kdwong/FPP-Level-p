import ClassicalFPP.SphericalActiveBlockAdjoint
import ClassicalFPP.SphericalActiveScalarSection

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- Off-diagonal solution of the commutator equation for scalar blocks
with distinct eigenvalues. The diagonal blocks of the solution vanish. -/
def offDiagonalSolution (w : I → ℂ) (X : Full) : Full :=
  Matrix.of fun a b ↦ (w b.1 - w a.1)⁻¹ * X a b

theorem entry_solution (w : I → ℂ) (X : Full) (i j : I) :
    entry (offDiagonalSolution w X) i j = (w j - w i)⁻¹ • entry X i j := rfl

theorem solution_skew (ρ : Small →ₗ[ℂ] Small) (w : I → ℂ) (X : Full)
    (hX : blockAdjoint ρ X = X) :
    Skew ρ (offDiagonalSolution w X) := by
  intro i j
  have hx : ρ (entry X i j) = entry X j i := by rw [← entry_adjoint,hX]
  rw [entry_solution,entry_solution,map_smul,hx,← neg_sub (w i) (w j),inv_neg,neg_smul]

theorem solution_decomposition (w : I → ℂ) (hw : Function.Injective w)
    (X : Full) (y : I → ℂ) (hy : ∀ i, entry X i i = y i • (1 : Small)) :
    X = scalarBlocks T y + ⁅offDiagonalSolution w X,scalarBlocks T w⁆ := by
  ext ⟨i,t⟩ ⟨j,u⟩
  rw [Ring.lie_def,Matrix.add_apply,Matrix.sub_apply]
  unfold scalarBlocks
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    have h₀ := congrArg (fun M : Small ↦ M t u) (hy i)
    change X (i,t) (i,u) = (y i • (1 : Small)) t u at h₀
    simp [Matrix.diagonal_apply,offDiagonalSolution,h₀,Matrix.one_apply]
  · have hn : w j - w i ≠ 0 := sub_ne_zero.mpr (hw.ne (Ne.symm h))
    simp only [Matrix.diagonal_apply,Prod.mk.injEq,h,false_and,if_false,zero_add,
      offDiagonalSolution,Matrix.of_apply]
    field_simp
    <;> ring

theorem diagonal_decomposition (ρ : Small →ₗ[ℂ] Small)
    (hc : ∀ a, ρ a = a → ∃ c : ℂ, a = c • 1)
    (w : I → ℂ) (hw : Function.Injective w)
    (X : Full) (hX : blockAdjoint ρ X = X) :
    ∃ y : I → ℂ, X = scalarBlocks T y + ⁅offDiagonalSolution w X,scalarBlocks T w⁆ := by
  have hx (i : I) : ρ (entry X i i) = entry X i i := by rw [← entry_adjoint,hX]
  choose y hy using fun i ↦ hc (entry X i i) (hx i)
  exact ⟨y,solution_decomposition w hw X y hy⟩

end ClassicalFPP.SectionNine.ActiveBlock
