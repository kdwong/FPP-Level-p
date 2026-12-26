import ClassicalFPP.SectionSixUnitaryNilradicalTrace
import Mathlib.Data.Matrix.Basis

/-! Identification of the matrix unitary nilradical with positive adjoint eigenspaces. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

def matrixGradingAction (a : J → ℝ) : Module.End ℂ (Matrix J J ℂ) :=
  LieModule.toEnd ℂ (Matrix J J ℂ) (Matrix J J ℂ) (Matrix.diagonal (fun i ↦ (a i : ℂ)))

def matrixPositiveGradingPart (a : J → ℝ) : Submodule ℂ (Matrix J J ℂ) :=
  ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (matrixGradingAction a).eigenspace z

theorem matrixGradingAction_entry (a : J → ℝ) (M : Matrix J J ℂ) (i j : J) :
    matrixGradingAction a M i j = ((a i : ℂ) - (a j : ℂ)) * M i j := by
  change (Matrix.diagonal (fun i ↦ (a i : ℂ)) * M -
    M * Matrix.diagonal (fun i ↦ (a i : ℂ))) i j = _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem matrixPositiveGradingPart_support (a : J → ℝ) {M : Matrix J J ℂ}
    (hM : M ∈ matrixPositiveGradingPart a) : ∀ i j, ¬ a j < a i → M i j = 0 := by
  induction hM using Submodule.iSup_induction' with
  | zero => intro i j _; rfl
  | add M N _ _ hM hN =>
    intro i j hij
    change M i j + N i j = 0
    rw [hM i j hij, hN i j hij, zero_add]
  | mem z M hM =>
    by_cases hz : 0 < z.re
    · have he : M ∈ (matrixGradingAction a).eigenspace z := by
        simpa only [iSup_pos hz] using hM
      intro i j hij
      by_contra hne
      have he' := congrArg (fun N : Matrix J J ℂ ↦ N i j)
        (Module.End.mem_eigenspace_iff.mp he)
      change matrixGradingAction a M i j = z * M i j at he'
      rw [matrixGradingAction_entry] at he'
      have hz' : (a i : ℂ) - (a j : ℂ) = z := mul_right_cancel₀ hne he'
      have hre := congrArg Complex.re hz'
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hle := not_lt.mp hij
      linarith
    · have he : M = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hM
      subst M
      intro i j _
      rfl

theorem matrixPositiveGradingPart_of_support (a : J → ℝ) {M : Matrix J J ℂ}
    (hM : ∀ i j, ¬ a j < a i → M i j = 0) : M ∈ matrixPositiveGradingPart a := by
  let U := matrixPositiveGradingPart a
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases hij : a j < a i
  · apply Submodule.mem_iSup_of_mem ((a i : ℂ) - (a j : ℂ))
    apply Submodule.mem_iSup_of_mem (show 0 < ((a i : ℂ) - (a j : ℂ)).re by
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos] using hij)
    apply Module.End.mem_eigenspace_iff.mpr
    ext p q
    change matrixGradingAction a (Matrix.single i j (M i j)) p q =
      ((a i : ℂ) - (a j : ℂ)) * Matrix.single i j (M i j) p q
    rw [matrixGradingAction_entry]
    simp only [Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rfl
    · simp
  · rw [hM i j hij, Matrix.single_zero]
    exact U.zero_mem

theorem mem_matrixPositiveGradingPart_iff (a : J → ℝ) (M : Matrix J J ℂ) :
    M ∈ matrixPositiveGradingPart a ↔ ∀ i j, ¬ a j < a i → M i j = 0 :=
  ⟨matrixPositiveGradingPart_support a, matrixPositiveGradingPart_of_support a⟩

/-- The noncompact matrix space is precisely the positive-grading part in the
negative eigenspace of the standard Cartan involution. -/
theorem unitary_noncompact_nilradical_identification {L R : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (a : L → ℝ) (b : R → ℝ) (M : Matrix (L ⊕ R) (L ⊕ R) ℂ) :
    M ∈ unitaryPositiveNoncompactMatrices a b ↔
      M ∈ matrixPositiveGradingPart (Sum.elim a b) ∧
        matrixTheta (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) M = -M := by
  rw [mem_matrixPositiveGradingPart_iff, matrixTheta_eq_neg_iff]
  constructor
  · rintro ⟨hL, hR, hLR, hRL⟩
    constructor
    · rintro (i | j) (i' | j') h
      · exact hL i i'
      · exact hLR i j' h
      · exact hRL j i' h
      · exact hR j j'
    · rintro (i | j) (i' | j') h
      · exact hL i i'
      · cases h
      · cases h
      · exact hR j j'
  · rintro ⟨hs, hθ⟩
    exact ⟨fun i j ↦ hθ (.inl i) (.inl j) rfl,
      fun i j ↦ hθ (.inr i) (.inr j) rfl,
      fun i j h ↦ hs (.inl i) (.inr j) h,
      fun j i h ↦ hs (.inr j) (.inl i) h⟩

end ClassicalFPP.SectionSix
