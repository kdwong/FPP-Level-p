import ClassicalFPP.SectionFiveQuaternionicFullCartan
import ClassicalFPP.SectionFiveQuaternionicDiagonalGrading

/-! Reality of the original quaternionic full-Cartan root grades. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "h₀" => quaternionicFullCartan ε hε

theorem quaternionicFullCartan_root_grading_real (a : I → ℝ)
    (γ : (h₀).root) :
    (γ.1 (quaternionicFullCartanParameter ε hε a)).im = 0 := by
  letI : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
  letI : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
  obtain ⟨X, hX, hXne⟩ := γ.1.exists_ne_zero
  have he : ⁅(quaternionicFullCartanParameter ε hε a : ℂ ⊗[ℝ] g₀), X⁆ =
      (γ.1 (quaternionicFullCartanParameter ε hε a)) • X :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hX
      (quaternionicFullCartanParameter ε hε a)
  have he' := congrArg (E) he
  change (E) ⁅(quaternionicFullCartanParameter ε hε a : ℂ ⊗[ℝ] g₀), X⁆ =
    (E) ((γ.1 (quaternionicFullCartanParameter ε hε a)) • X) at he'
  rw [(E).map_lie, map_smul] at he'
  have hp : (E) (quaternionicFullCartanParameter ε hε a : ℂ ⊗[ℝ] g₀) =
      (symplecticDiagonalParameter a).val :=
    quaternionicDiagonalGrading_matrix ε hε a
  rw [hp] at he'
  have hEn : (E) X ≠ 0 := by
    intro hz
    exact hXne ((E).injective (hz.trans (E).map_zero.symm))
  exact symplecticDiagonalParameter_eigenvalue_real a
    (γ.1 (quaternionicFullCartanParameter ε hε a)) ((E) X) hEn he'

end ClassicalFPP.SectionFive
