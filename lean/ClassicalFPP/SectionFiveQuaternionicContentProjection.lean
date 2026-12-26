import ClassicalFPP.SectionFiveQuaternionicContentLevi
import ClassicalFPP.SectionFiveQuaternionicGradedProjectionProperties
import ClassicalFPP.SectionFiveQuaternionicContentRootAlgebras

/-! The Levi projection associated with the contents of Lemma 5.1. -/

noncomputable section

open ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "h₀" => quaternionicFullCartan ε hε

def quaternionicContentLeviProjection (α : Weight p) (β : Weight q) :
    quaternionicContentParabolic α β →ₗ⁅ℂ⁆
      quaternionicContentLevi α β :=
  quaternionicGradedLeviProjection ε hε (quaternionicContentCoordinates α β)

theorem quaternionicContentLeviProjection_left
    (α : Weight p) (β : Weight q)
    (z : quaternionicContentLevi α β) :
    quaternionicContentLeviProjection α β
      ⟨(z : ℂ ⊗[ℝ] g₀), quaternionicContentLevi_le_parabolic α β z.property⟩ = z :=
  quaternionicGradedLeviProjection_left ε hε _ z

theorem quaternionicContentLeviProjection_kernel
    (α : Weight p) (β : Weight q)
    (x : quaternionicContentParabolic α β) :
    quaternionicContentLeviProjection α β x = 0 ↔
      (x : ℂ ⊗[ℝ] g₀) ∈ quaternionicContentRadical α β :=
  quaternionicGradedLeviProjection_kernel ε hε _ x

theorem quaternionicContentLeviProjection_kernel_fullRoot
    (α : Weight p) (β : Weight q)
    (x : quaternionicContentParabolic α β) :
    quaternionicContentLeviProjection α β x = 0 ↔
      (x : ℂ ⊗[ℝ] g₀) ∈
        positiveRootSubalgebra h₀
          (quaternionicFullCartanParameter ε hε
            (quaternionicContentCoordinates α β)) := by
  rw [quaternionicContentLeviProjection_kernel,
    quaternionicContentRadical_eq_fullPositiveRoot]

end ClassicalFPP.SectionFive
