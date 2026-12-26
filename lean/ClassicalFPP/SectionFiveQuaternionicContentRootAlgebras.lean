import ClassicalFPP.SectionFiveQuaternionicContentGrading
import ClassicalFPP.SectionFiveQuaternionicContentLevi
import ClassicalFPP.SectionFiveQuaternionicGradedRootAlgebras
import ClassicalFPP.SectionFiveQuaternionicFullGradingReal
import ClassicalFPP.RootGradedLeviRootSpaces

/-! Full-Cartan root descriptions of the content parabolic and its Levi. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "h₀" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) :=
  isKilling_complexification

theorem quaternionicContentParabolic_eq_fullRoot
    (α : Weight p) (β : Weight q) :
    quaternionicContentParabolic α β =
      nonnegativeRootSubalgebra h₀
        (quaternionicFullCartanParameter ε hε
          (quaternionicContentCoordinates α β)) :=
  quaternionicGradedParabolic_eq_fullRoot ε hε _

theorem quaternionicContentLevi_eq_fullZeroRoot
    (α : Weight p) (β : Weight q) :
    quaternionicContentLevi α β =
      zeroRealRootSubalgebra h₀
        (quaternionicFullCartanParameter ε hε
          (quaternionicContentCoordinates α β)) :=
  quaternionicGradedLevi_eq_fullZeroRoot ε hε _

theorem quaternionicContentRadical_eq_fullPositiveRoot
    (α : Weight p) (β : Weight q) :
    quaternionicContentRadical α β =
      positiveRootSubalgebra h₀
        (quaternionicFullCartanParameter ε hε
          (quaternionicContentCoordinates α β)) :=
  quaternionicGradedRadical_eq_fullPositiveRoot ε hε _

theorem quaternionicContentParabolic_root_space
    (α : Weight p) (β : Weight q) :
    (quaternionicContentParabolic α β).toSubmodule =
      (h₀).toSubmodule ⊔
        ⨆ γ : (h₀).root,
          ⨆ (_ : 0 ≤ (γ.1
            (quaternionicFullCartanParameter ε hε
              (quaternionicContentCoordinates α β))).re),
            (rootSpace h₀ (γ.1 : h₀ → ℂ)).toSubmodule := by
  rw [quaternionicContentParabolic_eq_fullRoot]
  exact nonnegativeRootSubalgebra_root_space h₀ _

theorem quaternionicContentLevi_root_space
    (α : Weight p) (β : Weight q) :
    (quaternionicContentLevi α β).toSubmodule =
      (h₀).toSubmodule ⊔
        ⨆ γ : (h₀).root,
          ⨆ (_ : (γ.1
            (quaternionicFullCartanParameter ε hε
              (quaternionicContentCoordinates α β))).re = 0),
            (rootSpace h₀ (γ.1 : h₀ → ℂ)).toSubmodule := by
  rw [quaternionicContentLevi_eq_fullZeroRoot]
  exact zeroRealRootSubalgebra_root_space h₀ _

theorem quaternionicContentFullCartan_root_grading_real
    (α : Weight p) (β : Weight q) (γ : (h₀).root) :
    (γ.1 (quaternionicFullCartanParameter ε hε
      (quaternionicContentCoordinates α β))).im = 0 :=
  quaternionicFullCartan_root_grading_real ε hε _ γ

end ClassicalFPP.SectionFive
