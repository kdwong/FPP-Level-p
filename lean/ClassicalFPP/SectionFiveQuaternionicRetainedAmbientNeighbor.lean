import ClassicalFPP.SectionFiveQuaternionicDetectingTailRows
import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors
import ClassicalFPP.SectionFiveQuaternionicRowWeight

/-! The prescribed retained-row detector gives an actual original ambient neighbour. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionFive

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification

/-- The canonical signed change in the actual retained row, together with
one box in the original zero tail, constructs an original ambient compact
neighbour. The retained tail may equal the entire ambient row. -/
theorem quaternionic_retained_ambient_detecting_neighbor
    (p q : ℕ) (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hδ : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight (p + 1) (q + 1) α β))
    (hspos : 0 < retainedRank β (zeroLength α)) :
    let a := zeroLength α
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let ha : 0 < a := lt_of_lt_of_le hspos (retainedRank_bounds hβ hab).2.1
    let i := tailIndex (zeroLength_le α) (⟨0, ha⟩ : Fin a)
    ∀ σ : Fin s ⊕ Fin s,
      ((∃ R, σ = .inr R ∧ tailWeight β hs R = 1 ∧
          ∀ j, R < j → tailWeight β hs j ≠ 1) ∨
        (∃ R, σ = .inl R ∧ tailWeight β hs R = 0 ∧
          ∀ j, j < R → tailWeight β hs j ≠ 0)) →
      ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
        (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight θ
          (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
            (minusculeRowWeight (fun j ↦ (α j : ℂ)) + minusculeSignedWeight (.inl i),
             minusculeRowWeight (fun j ↦ (β j : ℂ)) +
               minusculeSignedWeight (Sum.map (tailIndex hs) (tailIndex hs) σ))) ∧
        (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  intro a s hs ha i σ hc
  have hleft := quaternionic_zero_tail_first_box_admissible α hα ha
  have hright := quaternionic_tail_detecting_shift_admissible β hβ hs
    (retainedRank_bounds hβ hab).1 σ hc
  exact originalQuaternionic_signed_highest_neighbor p q δ α β hα hβ hδ
    (.inl i) (Sum.map (tailIndex hs) (tailIndex hs) σ) hleft.2.2 hright

end ClassicalFPP.SectionFive
