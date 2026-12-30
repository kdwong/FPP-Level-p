import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACartan

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace MatrixRealization
variable (M : MatrixRealization g I)

theorem diagonal_difference (i j : I) :
    ∃ X, M.φ X = single i i 1 - single j j 1 := by
  by_cases hij : i = j
  · exact ⟨0,by rw [hij,sub_self,map_zero]⟩
  obtain ⟨x,hx⟩ := M.units i j hij
  obtain ⟨y,hy⟩ := M.units j i (Ne.symm hij)
  exact ⟨⁅x,y⁆,(M.coordinates 0).unit_bracket hx hy⟩

/-- Every trace-zero diagonal occurs in a representation containing
the off-diagonal matrix units. -/
theorem exists_diagonal (u : I → ℂ) (hu : ∑ i, u i = 0) :
    ∃ X, M.φ X = Matrix.diagonal u := by
  classical
  rcases isEmpty_or_nonempty I with he|hne
  · exact ⟨0,Matrix.ext fun i ↦ isEmptyElim i⟩
  obtain ⟨j⟩ := hne
  choose x hx using fun i ↦ M.diagonal_difference i j
  refine ⟨∑ i, u i • x i,?_⟩
  rw [map_sum]
  simp_rw [map_smul,hx,smul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_smul,hu,zero_smul,sub_zero]
  ext p q
  rw [Matrix.sum_apply,Finset.sum_eq_single p]
  · simp [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply,eq_comm]
  · intro l _ hl
    simp [Matrix.smul_apply, Matrix.single_apply,hl,hl.symm]
  · simp

theorem paired_diagonal (s : I → I) (hs : Function.Involutive s)
    (u : I → ℂ) (hu : ∀ i, u (s i) = -u i) : ∃ X, M.φ X = Matrix.diagonal u := by
  apply M.exists_diagonal
  have he := Equiv.sum_comp (hs.toPerm) u
  change ∑ i, u (s i) = ∑ i, u i at he
  simp_rw [hu,Finset.sum_neg_distrib] at he
  exact (mul_eq_zero.mp (show (2:ℂ) * ∑ i, u i = 0 by
    rw [two_mul,← neg_eq_iff_add_eq_zero]; exact he)).resolve_left (by norm_num)

end MatrixRealization
end ClassicalFPP.SectionNine
