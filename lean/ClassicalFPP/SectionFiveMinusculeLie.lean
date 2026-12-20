import ClassicalFPP.SectionFiveMinusculeQuotient
import Mathlib.Algebra.Lie.Matrix

/-! The positive-root algebra inside the original symplectic matrix Lie algebra. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem minusculeDifferenceRoot_cartan (a : I → ℂ) (i j : I) :
    ⁅SectionFour.symplecticLevi (Matrix.diagonal a), minusculeDifferenceRoot i j⁆ =
      (a i - a j) • minusculeDifferenceRoot i j := by
  rw [minusculeDifferenceRoot, ← LieHom.map_lie, ← map_smul]
  congr 1
  ext b c
  by_cases hb : i = b <;> by_cases hc : j = c <;>
    simp [Ring.lie_def, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hb, hc]

theorem minusculeLongRoot_cartan (a : I → ℂ) (i : I) :
    ⁅SectionFour.symplecticLevi (Matrix.diagonal a), minusculeLongRoot i⁆ =
      (2 * a i) • minusculeLongRoot i := by
  simp only [minusculeLongRoot, SectionFour.symplecticUpper_lie,
    SectionFour.symmetricRoot_weight, map_smul, two_mul]

variable (n : ℕ)

theorem minusculePositiveAlgebra_cartan (a : Fin (n + 1) → ℂ)
    {X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ} (hX : X ∈ minusculePositiveAlgebra n) :
    ⁅SectionFour.symplecticLevi (Matrix.diagonal a), X⁆ ∈ minusculePositiveAlgebra n := by
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem X hX =>
    obtain ⟨s, rfl⟩ := hX
    have hs : minusculeSimpleSymplecticRoot n s ∈ minusculePositiveAlgebra n :=
      LieSubalgebra.subset_lieSpan (Set.mem_range_self s)
    cases s with
    | inl j =>
      change ⁅SectionFour.symplecticLevi (Matrix.diagonal a),
        minusculeDifferenceRoot j.castSucc j.succ⁆ ∈ _
      rw [minusculeDifferenceRoot_cartan]
      exact (minusculePositiveAlgebra n).smul_mem _ hs
    | inr j =>
      change ⁅SectionFour.symplecticLevi (Matrix.diagonal a), minusculeLongRoot (Fin.last n)⁆ ∈ _
      rw [minusculeLongRoot_cartan]
      exact (minusculePositiveAlgebra n).smul_mem _ hs
  | zero => simp
  | add X Y hX hY ihX ihY =>
    rw [lie_add]
    exact (minusculePositiveAlgebra n).add_mem ihX ihY
  | smul c X hX ih =>
    rw [lie_smul]
    exact (minusculePositiveAlgebra n).smul_mem c ih
  | lie X Y hX hY ihX ihY =>
    rw [leibniz_lie]
    exact (minusculePositiveAlgebra n).add_mem
      ((minusculePositiveAlgebra n).lie_mem ihX hY)
      ((minusculePositiveAlgebra n).lie_mem hX ihY)

end ClassicalFPP.SectionFive
