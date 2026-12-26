import ClassicalFPP.SectionFiveMinusculeLie
import ClassicalFPP.SectionFourMatrixOpposite
import ClassicalFPP.SectionFiveQuaternionicFactorRegular

/-! Matrix entries of the prescribed positive symplectic root algebra. -/

noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem upper_blocks_lie {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : LieAlgebra.Symplectic.sp I ℂ)
    (hX : X.val.toBlocks₂₁ = 0) (hY : Y.val.toBlocks₂₁ = 0) :
    (⁅X, Y⁆ : LieAlgebra.Symplectic.sp I ℂ).val.toBlocks₂₁ = 0 ∧
      (⁅X, Y⁆ : LieAlgebra.Symplectic.sp I ℂ).val.toBlocks₁₁ =
        ⁅X.val.toBlocks₁₁, Y.val.toBlocks₁₁⁆ := by
  change (X.val * Y.val - Y.val * X.val).toBlocks₂₁ = 0 ∧
    (X.val * Y.val - Y.val * X.val).toBlocks₁₁ = X.val.toBlocks₁₁ * Y.val.toBlocks₁₁ -
      Y.val.toBlocks₁₁ * X.val.toBlocks₁₁
  rw [← Matrix.fromBlocks_toBlocks X.val, ← Matrix.fromBlocks_toBlocks Y.val]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_multiply,
    hX, hY, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  constructor <;> ext i j <;>
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.fromBlocks]

/-- Positive symplectic matrices have zero lower-left block and strictly upper-triangular upper-left block. -/
theorem minusculePositiveAlgebra_blocks (n : ℕ)
    {X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ} (hX : X ∈ minusculePositiveAlgebra n) :
    X.val.toBlocks₂₁ = 0 ∧ X.val.toBlocks₁₁ ∈ matrixUpperStrictLie (n + 1) := by
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem X hX =>
    obtain ⟨s, rfl⟩ := hX
    cases s with
    | inl a =>
      refine ⟨rfl, ?_⟩
      change Matrix.single a.castSucc a.succ (1 : ℂ) ∈ matrixUpperStrictLie (n + 1)
      apply (matrixUpperStrictLie_mem_iff _ _).mpr
      intro i j hji
      by_cases hi : i = a.castSucc <;> by_cases hj : j = a.succ
      · subst i
        subst j
        change a.val + 1 ≤ a.val at hji
        exact (by omega : False).elim
      all_goals simp_all [Matrix.single, eq_comm]
    | inr a =>
      exact ⟨rfl, (matrixUpperStrictLie (n + 1)).zero_mem⟩
  | zero => exact ⟨rfl, (matrixUpperStrictLie (n + 1)).zero_mem⟩
  | add X Y _ _ hX hY =>
    constructor
    · change X.val.toBlocks₂₁ + Y.val.toBlocks₂₁ = 0
      rw [hX.1, hY.1, add_zero]
    · exact (matrixUpperStrictLie (n + 1)).add_mem hX.2 hY.2
  | smul c X _ hX =>
    constructor
    · change c • X.val.toBlocks₂₁ = 0
      rw [hX.1, smul_zero]
    · exact (matrixUpperStrictLie (n + 1)).smul_mem c hX.2
  | lie X Y _ _ hX hY =>
    obtain ⟨hC, hA⟩ := upper_blocks_lie X Y hX.1 hY.1
    exact ⟨hC, hA.symm ▸ (matrixUpperStrictLie (n + 1)).lie_mem hX.2 hY.2⟩

/-- The standard positive algebra has strictly upper-triangular upper-left entries in every rank. -/
theorem minusculeStandardPositive_upperLeft (r : ℕ)
    {X : LieAlgebra.Symplectic.sp (Fin r) ℂ}
    (hX : X ∈ positiveRootSubalgebra (minusculeCartan (I := Fin r))
      (minusculeStandardPositiveElement r)) (i j : Fin r) (hij : ¬ i < j) :
    X.val (.inl i) (.inl j) = 0 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hpos : X ∈ minusculePositiveAlgebra n := by
      simpa only [chosenMinusculeStandardPositiveElement_positiveAlgebra,
        minusculeStandardPositiveElement] using hX
    exact (matrixUpperStrictLie_mem_iff _ _).mp
      (minusculePositiveAlgebra_blocks n hpos).2 i j (le_of_not_gt hij)

end ClassicalFPP.SectionFive
