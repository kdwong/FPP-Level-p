import ClassicalFPP.SectionSixUnitaryNilradical

/-! Arbitrary unions of eigenspaces of a diagonal matrix grading. -/

noncomputable section
open Matrix Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem matrix_grading_entries (a : J → ℝ) (S : Set ℂ) (M : Matrix J J ℂ) :
    M ∈ (⨆ z ∈ S, (matrixGradingAction a).eigenspace z) ↔
      ∀ i j, (a i : ℂ) - (a j : ℂ) ∉ S → M i j = 0 := by
  constructor
  · intro h i j hij
    let p : Matrix J J ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    suffices (⨆ z ∈ S, (matrixGradingAction a).eigenspace z) ≤ LinearMap.ker p from
      LinearMap.mem_ker.mp (this h)
    refine iSup_le fun z ↦ iSup_le fun hz X hX ↦ ?_
    change X i j = 0
    by_contra hn
    have he := congrArg (fun N : Matrix J J ℂ ↦ N i j) (Module.End.mem_eigenspace_iff.mp hX)
    change matrixGradingAction a X i j = z * X i j at he
    rw [matrixGradingAction_entry] at he
    exact hij ((mul_right_cancel₀ hn he).symm ▸ hz)
  intro h
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hij : (a i : ℂ) - (a j : ℂ) ∈ S
  · apply Submodule.mem_iSup_of_mem ((a i : ℂ) - (a j : ℂ))
    apply Submodule.mem_iSup_of_mem hij
    apply Module.End.mem_eigenspace_iff.mpr
    ext u v
    change matrixGradingAction a (single i j (M i j)) u v =
      ((a i : ℂ) - (a j : ℂ)) * single i j (M i j) u v
    rw [matrixGradingAction_entry]
    simp only [single_apply]
    split_ifs with e
    · rcases e with ⟨rfl,rfl⟩
      rfl
    simp
  rw [h i j hij,single_zero]
  exact Submodule.zero_mem _

end ClassicalFPP.SectionSix
