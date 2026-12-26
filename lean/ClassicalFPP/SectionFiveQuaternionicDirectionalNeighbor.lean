import ClassicalFPP.SectionFiveQuaternionicSignedNeighbor
import ClassicalFPP.SectionFiveQuaternionicFixedBaseNeighbor
import ClassicalFPP.SectionFiveQuaternionicSignedHighestNeighbor
import ClassicalFPP.SectionFiveTransfer

/-! Directional compact neighbours above content one. -/

noncomputable section
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem minusculeShift_raise_eq {n : ℕ}
    (α : Weight n) (i : Fin n) :
    minusculeShift α (.inl i) =
      fun k ↦ (α k : ℤ) + if k = i then 1 else 0 := rfl

private theorem minusculeShift_lower_eq {n : ℕ}
    (α : Weight n) (i : Fin n) :
    minusculeShift α (.inr i) =
      fun k ↦ (α k : ℤ) - if k = i then 1 else 0 := by
  funext k
  by_cases hk : k = i <;> simp [minusculeShift, hk, sub_eq_add_neg]

private theorem minusculeShift_raise_nonnegative {n : ℕ}
    (α : Weight n) (i : Fin n) :
    ∀ k, 0 ≤ minusculeShift α (.inl i) k := by
  intro k
  rw [minusculeShift_raise_eq]
  change 0 ≤ (α k : ℤ) + (if k = i then 1 else 0)
  split_ifs <;> omega

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Raising the first row and lowering the second row above content one
produces an actual neighbour of the original quaternionic compact type. -/
theorem originalQuaternionic_raise_first_lower_second_neighbor
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun k ↦ (α k : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun k ↦ (β k : ℂ))))
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) + if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) - if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site β j)) :
    ∃ (δ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType τ η δ ∧
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight (.inl i)) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight (.inr j)) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inl i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inl i) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hi, minusculeShift_raise_nonnegative α i⟩
  have hsj : Antitone (minusculeShift β (.inr j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inr j) k := by
    rw [minusculeShift_lower_eq]
    have hc' : 1 < content (sites β α) (site β j) := by
      simpa only [sites, add_comm] using hc
    exact ⟨hj, lowering_nonnegative_above_one hβ hα j hj hc'⟩
  exact originalQuaternionic_signed_native_neighbor p q τ η α β hα hβ hτ hη
    (.inl i) (.inr j) hsi hsj

/-- Lowering the first row above content one and raising the second row
produces an actual neighbour of the original quaternionic compact type. -/
theorem originalQuaternionic_lower_first_raise_second_neighbor
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun k ↦ (α k : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun k ↦ (β k : ℂ))))
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) - if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) + if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∃ (δ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType τ η δ ∧
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight (.inr i)) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight (.inl j)) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inr i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inr i) k := by
    rw [minusculeShift_lower_eq]
    exact ⟨hi, lowering_nonnegative_above_one hα hβ i hi hc⟩
  have hsj : Antitone (minusculeShift β (.inl j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inl j) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hj, minusculeShift_raise_nonnegative β j⟩
  exact originalQuaternionic_signed_native_neighbor p q τ η α β hα hβ hτ hη
    (.inr i) (.inl j) hsi hsj

/-- The raising-first, lowering-second direction for a prescribed product
compact type. -/
theorem originalQuaternionic_raise_first_lower_second_neighbor_of_base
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
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) + if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) - if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site β j)) :
    ∃ (θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight (.inl i)) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight (.inr j)) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inl i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inl i) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hi, minusculeShift_raise_nonnegative α i⟩
  have hsj : Antitone (minusculeShift β (.inr j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inr j) k := by
    rw [minusculeShift_lower_eq]
    have hc' : 1 < content (sites β α) (site β j) := by
      simpa only [sites, add_comm] using hc
    exact ⟨hj, lowering_nonnegative_above_one hβ hα j hj hc'⟩
  exact originalQuaternionic_signed_neighbor_of_product_base p q τ η δ hδ
    α β hα hβ hτ hη (.inl i) (.inr j) hsi hsj

/-- The lowering-first, raising-second direction for a prescribed product
compact type. -/
theorem originalQuaternionic_lower_first_raise_second_neighbor_of_base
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
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) - if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) + if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∃ (θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight (.inr i)) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight (.inl j)) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inr i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inr i) k := by
    rw [minusculeShift_lower_eq]
    exact ⟨hi, lowering_nonnegative_above_one hα hβ i hi hc⟩
  have hsj : Antitone (minusculeShift β (.inl j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inl j) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hj, minusculeShift_raise_nonnegative β j⟩
  exact originalQuaternionic_signed_neighbor_of_product_base p q τ η δ hδ
    α β hα hβ hτ hη (.inr i) (.inl j) hsi hsj

/-- Above content one, raising the first row and lowering the second
gives a neighbour with its ambient highest weight identified. -/
theorem originalQuaternionic_raise_first_lower_second_highest_neighbor_of_base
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
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) + if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) - if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site β j)) :
    ∃ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight θ
        (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
          (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight (.inl i),
            minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight (.inr j))) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inl i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inl i) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hi, minusculeShift_raise_nonnegative α i⟩
  have hsj : Antitone (minusculeShift β (.inr j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inr j) k := by
    rw [minusculeShift_lower_eq]
    have hc' : 1 < content (sites β α) (site β j) := by
      simpa only [sites, add_comm] using hc
    exact ⟨hj, lowering_nonnegative_above_one hβ hα j hj hc'⟩
  exact originalQuaternionic_signed_highest_neighbor_of_base p q τ η δ hδ
    α β hα hβ hτ hη (.inl i) (.inr j) hsi hsj

/-- Above content one, lowering the first row and raising the second
gives a neighbour with its ambient highest weight identified. -/
theorem originalQuaternionic_lower_first_raise_second_highest_neighbor_of_base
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
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) - if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) + if k = j then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∃ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight θ
        (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
          (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight (.inr i),
            minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight (.inl j))) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  have hsi : Antitone (minusculeShift α (.inr i)) ∧
      ∀ k, 0 ≤ minusculeShift α (.inr i) k := by
    rw [minusculeShift_lower_eq]
    exact ⟨hi, lowering_nonnegative_above_one hα hβ i hi hc⟩
  have hsj : Antitone (minusculeShift β (.inl j)) ∧
      ∀ k, 0 ≤ minusculeShift β (.inl j) k := by
    rw [minusculeShift_raise_eq]
    exact ⟨hj, minusculeShift_raise_nonnegative β j⟩
  exact originalQuaternionic_signed_highest_neighbor_of_base p q τ η δ hδ
    α β hα hβ hτ hη (.inr i) (.inl j) hsi hsj

end ClassicalFPP.SectionFive
