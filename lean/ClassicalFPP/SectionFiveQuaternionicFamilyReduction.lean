import AlgebraicFPP.Symplectic.QuaternionicLongConstruction
import AlgebraicFPP.Symplectic.QuaternionicDeformationFromLong

/-! The selected quotients in Proposition 5.3. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct CategoryTheory.MonObj BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  TauCeti.GeneralLinear.coordinateHopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- For the original lowest type of Proposition 5.2, injectivity of the complementary
intertwiner on the detecting type implies the selected deformation property. -/
theorem quaternionicResidualSelectedFamily_of_chamberInjectivity
    (hQuaternionicKS : QuaternionicStandardIntertwinersStatement.{0})
    (hChamber : QuaternionicChamberCriterion)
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
      Nonempty (QuaternionicSelectedDeformation s m lam F δ τ) :=
  quaternionicResidualSelectedFamily_of_long s m lam hlam F hs δ hδ
    (quaternionicSelectedLong_exists hQuaternionicKS hChamber s m lam hlam F hs δ hδ hlowest)

end ClassicalFPP.SectionFive
