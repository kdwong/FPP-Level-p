import AlgebraicFPP.Symplectic.SignedSymplecticDiagonal
import ClassicalFPP.SectionSixUnitaryNilradical

/-! Adjoint eigenspaces on the upper block of a symplectic Levi. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]
  (E : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ)
  (H : g) (v : I → ℂ) (h : E H = symplecticLevi (Matrix.diagonal v))
  (S : Set ℂ)

local notation "U" => (⨆ z ∈ S, (LieAlgebra.ad ℂ g H).eigenspace z)

include h in
private theorem grading_support {X : g} (hX : X ∈ U) :
    ∀ i j : I, v i - v j ∉ S → (E X).val (.inl i) (.inl j) = 0 := by
  induction hX using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact fun _ _ _ ↦ rfl
  | add x y _ _ hx hy =>
    intro i j hij
    rw [map_add]
    exact (congrArg₂ (· + ·) (hx i j hij) (hy i j hij)).trans (zero_add _)
  | mem z X hX =>
    by_cases hz : z ∈ S
    · have he : X ∈ (LieAlgebra.ad ℂ g H).eigenspace z := by
        simpa only [iSup_pos hz] using hX
      have he' : ⁅H,X⁆ = z • X := Module.End.mem_eigenspace_iff.mp he
      have hE := congrArg E he'
      rw [E.map_lie,h,map_smul] at hE
      intro i j hij
      have ha := congrArg (fun Z : LieAlgebra.Symplectic.sp I ℂ ↦
        Z.val (.inl i) (.inl j)) hE
      change ⁅(symplecticLevi (Matrix.diagonal v)).val,(E X).val⁆ (.inl i) (.inl j) =
        z * (E X).val (.inl i) (.inl j) at ha
      rw [symplecticLevi_diagonal_matrix,symplectic_diagonal_bracket] at ha
      by_contra hn
      exact hij ((show v i - v j = z from mul_right_cancel₀ hn ha).symm ▸ hz)
    · have h0 : X = 0 := by simpa only [iSup_neg hz,Submodule.mem_bot] using hX
      rw [h0,map_zero]
      exact fun _ _ _ ↦ rfl

include h in
private theorem grading_single (i j : I) (x : ℂ) (hij : v i - v j ∈ S) :
    E.symm (symplecticLevi (Matrix.single i j x)) ∈ U := by
  apply Submodule.mem_iSup_of_mem (v i - v j)
  apply Submodule.mem_iSup_of_mem hij
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H,E.symm (symplecticLevi (Matrix.single i j x))⁆ =
    (v i - v j) • E.symm (symplecticLevi (Matrix.single i j x))
  apply (show Function.Injective E from E.injective)
  rw [E.map_lie,h,map_smul,LieEquiv.apply_symm_apply,← LieHom.map_lie,← map_smul]
  apply congrArg symplecticLevi
  apply Matrix.ext
  intro a b
  rw [symplectic_diagonal_bracket,Matrix.smul_apply,Matrix.single_apply]
  split_ifs with he
  · rcases he with ⟨rfl,rfl⟩
    rfl
  · simp

include h in
/-- In a diagonal grading, a Levi matrix belongs to the sum of
adjoint eigenspaces indexed by S exactly when every nonzero upper-block
entry has its row difference in S. -/
theorem siegel_grading_iff (X : g) (M : Matrix I I ℂ) (hX : E X = symplecticLevi M) :
    X ∈ U ↔ ∀ i j : I, v i - v j ∉ S → M i j = 0 := by
  constructor
  · intro hx i j hij
    have he := grading_support E H v h S hx i j hij
    rw [hX] at he
    exact he
  intro hm
  rw [← E.symm_apply_apply X,hX,Matrix.matrix_eq_sum_single M,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum,map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases hij : v i - v j ∈ S
  · exact grading_single E H v h S i j _ hij
  rw [hm _ _ hij,Matrix.single_zero,map_zero,map_zero]
  exact Submodule.zero_mem _

end ClassicalFPP.SectionFour
