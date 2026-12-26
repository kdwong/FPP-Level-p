import ClassicalFPP.SectionFiveQuaternionicFixedBaseNeighbor
import ClassicalFPP.SectionFiveQuaternionicProductHighest

/-! Highest weights of signed compact neighbours in the original product. -/

noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Every admissible pair of signed shifts has an actual neighbour of a
specified product compact type, with its ambient highest weight identified. -/
theorem originalQuaternionic_signed_highest_neighbor_of_base
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hδ : SectionFour.IsRationalProductCompactType τ η δ)
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun k ↦ (α k : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun k ↦ (β k : ℂ))))
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ k, 0 ≤ minusculeShift α s k)
    (ht : Antitone (minusculeShift β t) ∧
      ∀ k, 0 ≤ minusculeShift β t k) :
    ∃ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight θ
        (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
          (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight s,
            minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight t)) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  obtain ⟨θ, σ₁, σ₂, hprod, hw₁, hw₂, hn⟩ :=
    originalQuaternionic_signed_neighbor_of_product_base p q τ η δ hδ
      α β hα hβ hτ hη s t hs ht
  exact ⟨θ, originalQuaternionic_productType_highestWeight p q σ₁ σ₂ θ
    hprod _ _ hw₁ hw₂, hn⟩

end ClassicalFPP.SectionFive
