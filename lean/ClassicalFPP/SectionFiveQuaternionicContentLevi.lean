import ClassicalFPP.SectionFiveQuaternionicContentGrading
import ClassicalFPP.SectionFiveQuaternionicGradedLevi

/-! The Levi and radical associated with the contents of Lemma 5.1. -/

noncomputable section

open ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε

/-- The zero-grade Levi subalgebra determined by the content coordinates. -/
def quaternionicContentLevi (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedLevi ε hε (quaternionicContentCoordinates α β)

/-- The positive-grade radical determined by the content coordinates. -/
def quaternionicContentRadical (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedRadical ε hε (quaternionicContentCoordinates α β)

theorem quaternionicContentParabolic_levi_sup_radical
    (α : Weight p) (β : Weight q) :
    (quaternionicContentParabolic α β).toSubmodule =
      (quaternionicContentLevi α β).toSubmodule ⊔
        (quaternionicContentRadical α β).toSubmodule :=
  quaternionicGradedParabolic_levi_sup_radical ε hε _

theorem quaternionicContentLevi_le_parabolic
    (α : Weight p) (β : Weight q) :
    quaternionicContentLevi α β ≤ quaternionicContentParabolic α β :=
  quaternionicGradedLevi_le_parabolic ε hε _

theorem quaternionicContentLevi_disjoint_radical
    (α : Weight p) (β : Weight q) :
    Disjoint (quaternionicContentLevi α β).toSubmodule
      (quaternionicContentRadical α β).toSubmodule :=
  quaternionicGradedLevi_disjoint_radical ε hε _

theorem quaternionicContentParabolic_lie_radical
    (α : Weight p) (β : Weight q) {x y : ℂ ⊗[ℝ] g₀}
    (hx : x ∈ quaternionicContentParabolic α β)
    (hy : y ∈ quaternionicContentRadical α β) :
    ⁅x, y⁆ ∈ quaternionicContentRadical α β :=
  quaternionicGradedParabolic_lie_radical ε hε _ hx hy

end ClassicalFPP.SectionFive
