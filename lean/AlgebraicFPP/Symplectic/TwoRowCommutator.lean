import ClassicalFPP.SectionFourMatrixRootOperators

/-! The centralizer of a diagonal operator with two eigenvalues
on a matrix summand of a reductive Lie algebra. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G S : Type} [LieRing G] [LieAlgebra ℂ G] [LieRing S] [LieAlgebra ℂ S]
  {m : ℕ} (E : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ G)
  (Z : G) (z : Fin m → ℂ) (hz : (E.symm Z).1 = diagonal z)

include hz in
theorem centralizer_entry (Y : G) (hY : ⁅Z,Y⁆ = 0)
    (i j : Fin m) (hij : (E.symm Y).1 i j ≠ 0) : z i = z j := by
  have h : ⁅(E.symm Z).1,(E.symm Y).1⁆ = 0 := by
    change (⁅E.symm Z,E.symm Y⁆).1 = 0
    rw [← E.symm.map_lie,hY,map_zero]
    rfl
  rw [hz,Ring.lie_def,sub_eq_zero] at h
  have he := congrArg (fun X ↦ X i j) h
  simp only [diagonal_mul,mul_diagonal] at he
  exact mul_right_cancel₀ hij (he.trans (mul_comm _ _))

include hz in
theorem centralizer_unit (i j : Fin m) (hij : z i = z j) :
    ⁅Z,E (single i j 1,0)⁆ = 0 := by
  apply (show Function.Injective E.symm from E.symm.injective)
  rw [E.symm.map_lie,E.symm_apply_apply,map_zero]
  refine Prod.ext ?_ (show ⁅(E.symm Z).2,(0 : S)⁆ = 0 from lie_zero _)
  change ⁅(E.symm Z).1, single i j (1 : ℂ)⁆ = 0
  rw [hz,Ring.lie_def,sub_eq_zero]
  ext u v
  rw [diagonal_mul,mul_diagonal,single_apply]
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩
    simpa using hij
  simp

end ClassicalFPP.SectionFour
