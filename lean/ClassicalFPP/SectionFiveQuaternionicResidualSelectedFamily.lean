import ClassicalFPP.SectionFiveQuaternionicChamberInjectivity
import ClassicalFPP.SectionFiveQuaternionicFamilyReduction

/-! The selected family for the residual representation in Proposition 5.3. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- The normalized residual family for an antitone row with its original
lowest type. Proposition 5.2 supplies the two hypotheses on this type. -/
theorem quaternionicResidualSelectedFamily
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (s m : ℕ) (lam : Weight s) (hlam : Antitone lam)
    (F : QuaternionicDeformationParameters s m lam) (hs : 0 < s)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (hlowest : ∀ x : Fin s → ℝ,
      letI := δ.action
      let S := quaternionicResidualOrdinaryStandardModule s m lam x
      letI := S.coaction
      (originalQuaternionicCompactWeightData (s + m) s).IsLowest S.coaction δ ∧
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ]
          quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (Fin δ.dim → ℂ) S.V) = 1) :
    ∃ (σ : Fin s ⊕ Fin s)
      (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)),
      ((∃ R, σ = .inr R ∧ lam R = 1 ∧ ∀ j, R < j → lam j ≠ 1) ∨
       (∃ R, σ = .inl R ∧ lam R = 0 ∧ ∀ j, j < R → lam j ≠ 0)) ∧
      (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
        (originalQuaternionicCompactWeightEquiv (s + m) s
          (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
           minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ)) ∧
      (originalQuaternionicCompactWeightData (s + m) s).IsNeighbor δ τ ∧
      Nonempty (QuaternionicSelectedDeformation s m lam F δ τ) := by
  with_reducible_and_instances
    exact quaternionicResidualSelectedFamily_of_chamberInjectivity (hQuaternionicKS := hQuaternionicKS)
      quaternionicChamber_detecting_injective s m lam hlam F hs δ hδ hlowest

end ClassicalFPP.SectionFive
