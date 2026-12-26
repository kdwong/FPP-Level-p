import ClassicalFPP.SectionFiveQuaternionicDeformationRows
import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors

/-! The two ambient highest-weight neighbours prescribed in Proposition 5.3. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] originalQuaternionicCompactWeightEquiv

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)

local notation "W" => originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)

variable (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
  (hδ : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight δ
    (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
    (minusculeRowWeight (fun i ↦ (a i : ℂ)), minusculeRowWeight (fun j ↦ (b j : ℂ)))))

include ha hb hδ

/-- Raising the first zero and lowering the last one gives the negative
neighbour prescribed in Proposition 5.3, in the original compact category. -/
theorem quaternionicDeformation_minus_neighbor (hz : ∃ i, a i = 0) (hone : ∃ j, b j = 1) :
    ∃ (i : Fin (p + 1)) (j : Fin (q + 1))
      (θ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1))),
      a i = 0 ∧ (∀ k, k < i → a k ≠ 0) ∧ b j = 1 ∧ (∀ k, j < k → b k ≠ 1) ∧
      (D).IsHighestWeight θ (W
        (minusculeRowWeight (fun k ↦ (a k : ℂ)) + minusculeSignedWeight (.inl i),
          minusculeRowWeight (fun k ↦ (b k : ℂ)) + minusculeSignedWeight (.inr j))) ∧
      (D).IsNeighbor δ θ :=
  (quaternionic_exists_first_zero a hz).elim fun i hi ↦
    (quaternionic_exists_last_one b hone).elim fun j hj ↦
      (originalQuaternionic_signed_highest_neighbor p q δ a b ha hb hδ
        (.inl i) (.inr j)
        (quaternionic_raise_first_zero_admissible a ha i hi.1 hi.2)
        (quaternionic_lower_last_one_admissible b hb j hj.1 hj.2)).elim fun θ hθ ↦
          ⟨i, j, θ, hi.1, hi.2, hj.1, hj.2, hθ⟩

/-- Raising the first zeros in both rows gives the positive neighbour
prescribed in Proposition 5.3, in the original compact category. -/
theorem quaternionicDeformation_plus_neighbor (hza : ∃ i, a i = 0) (hzb : ∃ j, b j = 0) :
    ∃ (i : Fin (p + 1)) (j : Fin (q + 1))
      (θ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1))),
      a i = 0 ∧ (∀ k, k < i → a k ≠ 0) ∧ b j = 0 ∧ (∀ k, k < j → b k ≠ 0) ∧
      (D).IsHighestWeight θ (W
        (minusculeRowWeight (fun k ↦ (a k : ℂ)) + minusculeSignedWeight (.inl i),
          minusculeRowWeight (fun k ↦ (b k : ℂ)) + minusculeSignedWeight (.inl j))) ∧
      (D).IsNeighbor δ θ :=
  (quaternionic_exists_first_zero a hza).elim fun i hi ↦
    (quaternionic_exists_first_zero b hzb).elim fun j hj ↦
      (originalQuaternionic_signed_highest_neighbor p q δ a b ha hb hδ
        (.inl i) (.inl j)
        (quaternionic_raise_first_zero_admissible a ha i hi.1 hi.2)
        (quaternionic_raise_first_zero_admissible b hb j hj.1 hj.2)).elim fun θ hθ ↦
          ⟨i, j, θ, hi.1, hi.2, hj.1, hj.2, hθ⟩

end ClassicalFPP.SectionFive
