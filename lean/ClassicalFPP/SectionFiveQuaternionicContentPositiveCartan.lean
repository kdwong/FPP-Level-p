import ClassicalFPP.AdaptedPositiveCartan
import ClassicalFPP.SectionFiveQuaternionicContentRootAlgebras

/-! A regular full positive Cartan adapted to the quaternionic content grading. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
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

def quaternionicContentPositiveCartan (α : Weight p) (β : Weight q) :
    PositiveCartan (ℂ ⊗[ℝ] g₀) :=
  positiveCartanAdaptedTo h₀
    (quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β))

theorem quaternionicContentPositiveCartan_adapted
    (α : Weight p) (β : Weight q)
    (γ : (quaternionicContentPositiveCartan α β).h.root)
    (hγ : (quaternionicContentPositiveCartan α β).rootBase.IsPos γ) :
    0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
      (quaternionicContentCoordinates α β))).re :=
  positiveCartanAdaptedTo_adapted h₀ _ γ hγ

end ClassicalFPP.SectionFive
