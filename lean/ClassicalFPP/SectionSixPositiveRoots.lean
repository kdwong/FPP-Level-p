import ClassicalFPP.SectionSixNilradical

/-! Identification of the positive-grading orthogonal matrices with the
sum of the strictly positive adjoint eigenspaces. -/

noncomputable section
open Matrix Module Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

def orthogonalGradingAction (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) : Module.End ℂ L[opp] :=
  LieModule.toEnd ℂ L[opp] L[opp]
    (orthogonalPairingDiagonal opp ho (fun i ↦ (a i : ℂ)) (by
      intro i
      rw [ha, Complex.ofReal_neg]))

/-- The sum of the strictly positive adjoint eigenspaces of the grading. -/
def orthogonalPositivePart (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) : Submodule ℂ L[opp] :=
  ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (orthogonalGradingAction opp ho a ha).eigenspace z

theorem orthogonalGradingAction_entry (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (M : L[opp]) (i j : J) :
    (orthogonalGradingAction opp ho a ha M).val i j =
      ((a i : ℂ) - (a j : ℂ)) * M.val i j := by
  change (Matrix.diagonal (fun i ↦ (a i : ℂ)) * M.val -
    M.val * Matrix.diagonal (fun i ↦ (a i : ℂ))) i j = _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem orthogonalPositivePart_support (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) {M : L[opp]}
    (hM : M ∈ orthogonalPositivePart opp ho a ha) :
    ∀ i j, ¬ a j < a i → M.val i j = 0 := by
  induction hM using Submodule.iSup_induction' with
  | zero => intro i j _; rfl
  | add M N _ _ hM hN =>
    intro i j hij
    change M.val i j + N.val i j = 0
    rw [hM i j hij, hN i j hij, zero_add]
  | mem z M hM =>
    by_cases hz : 0 < z.re
    · have he : M ∈ (orthogonalGradingAction opp ho a ha).eigenspace z := by
        simpa only [iSup_pos hz] using hM
      intro i j hij
      by_contra hne
      have he' := congrArg (fun N : L[opp] ↦ N.val i j)
        (Module.End.mem_eigenspace_iff.mp he)
      change (orthogonalGradingAction opp ho a ha M).val i j = z * M.val i j at he'
      rw [orthogonalGradingAction_entry] at he'
      have hz' : (a i : ℂ) - (a j : ℂ) = z := mul_right_cancel₀ hne he'
      have hre := congrArg Complex.re hz'
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hle := not_lt.mp hij
      linarith
    · have he : M = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hM
      subst M
      intro i j _
      rfl

theorem orthogonalPositivePart_of_support (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) {M : L[opp]}
    (hM : ∀ i j, ¬ a j < a i → M.val i j = 0) :
    M ∈ orthogonalPositivePart opp ho a ha := by
  let U := orthogonalPositivePart opp ho a ha
  have hsum : (2 : ℂ)⁻¹ • ∑ i, ∑ j, M.val i j •
      orthogonalPairingRootVector opp ho i j ∈ U := by
    apply U.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    by_cases hij : a j < a i
    · apply U.smul_mem
      apply Submodule.mem_iSup_of_mem ((a i : ℂ) - (a j : ℂ))
      apply Submodule.mem_iSup_of_mem (show 0 < ((a i : ℂ) - (a j : ℂ)).re by
        simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos] using hij)
      apply Module.End.mem_eigenspace_iff.mpr
      exact lie_orthogonalPairingDiagonal_rootVector opp ho _ _ i j
    · rw [hM i j hij, zero_smul]
      exact U.zero_mem
  rwa [← orthogonalPairing_eq_sum_rootVectors opp ho M] at hsum

theorem mem_orthogonalPositivePart_iff (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (M : L[opp]) :
    M ∈ orthogonalPositivePart opp ho a ha ↔
      ∀ i j, ¬ a j < a i → M.val i j = 0 :=
  ⟨orthogonalPositivePart_support opp ho a ha, orthogonalPositivePart_of_support opp ho a ha⟩

theorem noncompact_nilradical_identification (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (c : J → Bool) (M : L[opp]) :
    M.val ∈ positiveNoncompactMatrices opp a c ↔
      M ∈ orthogonalPositivePart opp ho a ha ∧ matrixTheta c M.val = -M.val := by
  rw [mem_positiveNoncompactMatrices_iff opp ho, mem_orthogonalPositivePart_iff opp ho a ha]
  exact and_iff_right M.property

end ClassicalFPP.SectionSix
