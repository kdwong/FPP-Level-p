import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveQuaternionicRowWeight

/-! An actual compact product realization of the detecting type, with
both highest rows and their respective degree and shift conditions. -/


noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Chamber

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

theorem detecting_factors (s m : ℕ) (hs : 0 < s) (lam : Weight s)
    (σ : Fin s ⊕ Fin s)
    (hAdmissible : Antitone (minusculeShift lam σ) ∧ ∀ i, 0 ≤ minusculeShift lam σ i)
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hτweight : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight τ
      (originalQuaternionicCompactWeightEquiv (s + m) s
        (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
          minusculeRowWeight (fun j ↦ (lam j : ℂ)) + minusculeSignedWeight σ))) :
    ∃ (D : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
      (E : CompactType (quaternionicCompactCoordinateAlgebra s))
      (ξ : Weight (s + m)) (η : Weight s),
      SectionFour.IsRationalProductCompactType D E τ ∧
      (∑ i, ξ i) = 1 ∧ (∀ i, (η i : ℤ) = minusculeShift lam σ i) ∧
      OriginalCompactFactorHighest (s + m) D (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) ∧
      OriginalCompactFactorHighest s E (minusculeRowWeight (fun i ↦ (η i : ℂ))) := by
  classical
  obtain ⟨detectingPositive, detectingNegative, hDetectingProduct⟩ :=
    originalQuaternionic_compactType_product_decomposition_all_ranks (s + m) s τ
  have hDetectingFactorHighest :=
    originalQuaternionic_productType_highest_equations_all_ranks (s + m) s
      detectingPositive detectingNegative τ hDetectingProduct _ _ hτweight
  let detectingPositiveRow : Weight (s + m) := Pi.single (⟨0, by omega⟩ : Fin (s + m)) 1
  let detectingNegativeRow : Weight s := fun i ↦ (minusculeShift lam σ i).toNat
  have hDetectingPositiveDegree : (∑ i, detectingPositiveRow i) = 1 := by
    simp [detectingPositiveRow]
  have hDetectingNegativeCast (i : Fin s) :
      (detectingNegativeRow i : ℤ) = minusculeShift lam σ i := by
    dsimp [detectingNegativeRow]
    have h := hAdmissible.2 i
    omega
  have hDetectingNegativeComplex (i : Fin s) :
      (detectingNegativeRow i : ℂ) = (lam i : ℂ) +
        Sum.elim (fun j ↦ if i = j then 1 else 0) (fun j ↦ if i = j then -1 else 0) σ := by
    have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (hDetectingNegativeCast i)
    rcases σ with j | j <;> by_cases hij : i = j <;>
      simpa [minusculeShift, hij] using h
  have hDetectingPositiveWeight :
      minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ)) =
        minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))) := by
    simp [detectingPositiveRow, minusculeRowWeight, minusculeSignedWeight,
      Pi.single_apply, ite_smul]
  have hDetectingNegativeWeight :
      minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ)) =
        minusculeRowWeight (fun i ↦ (lam i : ℂ)) + minusculeSignedWeight σ := by
    simp only [minusculeRowWeight, hDetectingNegativeComplex, add_smul, Finset.sum_add_distrib]
    cases σ <;> simp [minusculeSignedWeight, ite_smul]
  have hDetectingPositiveHighest : OriginalCompactFactorHighest (s + m) detectingPositive
      (minusculeRowWeight (fun i ↦ (detectingPositiveRow i : ℂ))) := by
    simpa only [hDetectingPositiveWeight] using hDetectingFactorHighest.1
  have hDetectingNegativeHighest : OriginalCompactFactorHighest s detectingNegative
      (minusculeRowWeight (fun i ↦ (detectingNegativeRow i : ℂ))) := by
    simpa only [hDetectingNegativeWeight] using hDetectingFactorHighest.2
  exact ⟨detectingPositive, detectingNegative, detectingPositiveRow, detectingNegativeRow,
    hDetectingProduct, hDetectingPositiveDegree, hDetectingNegativeCast,
    hDetectingPositiveHighest, hDetectingNegativeHighest⟩

end ClassicalFPP.SectionFive.Chamber
