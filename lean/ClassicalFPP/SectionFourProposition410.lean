import ClassicalFPP.SectionFourTrivialAmbient
import ClassicalFPP.SectionFourTrivialCompactDetection
import ClassicalFPP.SectionFourTrivialLineWeight
import ClassicalFPP.SectionFourTrivialSign
import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeSelectedImage
import ClassicalFPP.OrdinaryAlgebraicCharacterTwist
import ClassicalFPP.SectionFourTrivialStageCharacter

/-! The detecting compact constituent and ambient weight in Proposition 4.10. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- Compact detection for the actual inducing coefficient of the enlarged
split flag. A nonzero compact map into the coefficient supplies the
moving-line sign through equivariance. -/
theorem plateauTrivialLine_compactDetection {r m R j b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) (η : Fin (r + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (η i : ℂ))))
    (hcap : η 0 ≤ (m + 1 : ℕ))
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra (r + 1))
      (symmetricMatrices (Fin (r + 1))))
    (hc : originalCompactMatrixAction (r + 1) c = symmetricMatrixLieHom)
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) :
    let w := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
    let ind := lemma47SplitInducingCoefficient (n := r + 1) (m := m) (R := R) (j := j) (b := b)
      e d hd he (m + 1) k hk H
    ∀ (φ : (Fin δ.dim → ℂ) →ₗ[ℂ] ind.V), φ ≠ 0 →
      (∀ (p : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ) u,
        φ (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := r + 1) w).toAlgHom)
          δ.action u) = atPoint p ind.coaction (φ u)) →
      ∃ (γ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) (τ : Fin (r + 1) → ℤ),
        (originalNativeCompactWeightData (r + 1)).IsHighestWeight γ
          (originalNativeCompactWeight (r + 1) (fun i ↦ (τ i : ℂ))) ∧
        τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧
        letI := γ.action
        letI := compactPieriTensorCoaction δ c
        ∃ (f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1))
          (Fin γ.dim → ℂ) ((Fin δ.dim → ℂ) ⊗[ℂ] symmetricMatrices (Fin (r + 1))))
          (u : Fin γ.dim → ℂ), movingLineTensorEvaluation (S.map (plateauTrivialLineAxis e)) φ (f u) ≠ 0 := by
  intro w ind φ hφ hmap
  have hsign := plateauTrivialLine_evaluation_sign (n := r + 1) (m := m) (R := R) (j := j) (b := b)
    e d hd he δ.action k hk H φ hmap a
  obtain ⟨u, ξ, hu, hev, hpar⟩ := exists_detected_weight_of_trivialLine_sign δ η hδ φ hφ
    (plateauTrivialLineAxis e a) m hsign
  exact exists_trivialLine_detecting_compactType δ η hδ (m + 1 : ℕ) hcap c hc
    (S.map (plateauTrivialLineAxis e)) (plateauTrivialLineAxis e a) (Finset.mem_map_of_mem _ ha)
    φ u ξ hu hev hpar

/-- For the shifted lowest compact weight on the retained plateau
interval, a nonempty set of moving lines with the prescribed sign
produces a detecting constituent below the bound `m+2`. Restoring the
shift gives a horizontal strip in the original compact weight. The
statement uses the compact evaluation on the inducing coefficient and
the upper symmetric-square coaction. -/
theorem trivialLine_detecting_weight_and_ambient_strip {n r p : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (η : Fin (r + 1) → ℤ)
    (hlen : (positiveIndices μ).card - p + (r + 1) ≤ n)
    (hη : ∀ i : Fin (r + 1), μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (m : ℕ) (hm : m = p - retainedNegativeCount μ p) (hcap : η 0 ≤ (m + 1 : ℕ))
    (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (η i : ℂ))))
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra (r + 1))
      (symmetricMatrices (Fin (r + 1))))
    (hd : originalCompactMatrixAction (r + 1) d = symmetricMatrixLieHom)
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (φ : (Fin δ.dim → ℂ) →ₗ[ℂ] F) (hφ : φ ≠ 0)
    (S : Finset (Fin (r + 1))) (a : Fin (r + 1)) (ha : a ∈ S)
    (hsign : ∀ w, φ (atPoint (nativeLineSignPoint a) δ.action w) = (-1 : ℂ) ^ m • φ w) :
    ∃ (γ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
      (τ : Fin (r + 1) → ℤ) (ν : Fin n → ℤ),
      (originalNativeCompactWeightData (r + 1)).IsHighestWeight γ
        (originalNativeCompactWeight (r + 1) (fun i ↦ (τ i : ℂ))) ∧
      τ 0 ≤ (m + 1 : ℕ) + 1 ∧ IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
      (∀ i : Fin (r + 1), ν ⟨(positiveIndices μ).card - p + i.val, by
          have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
          have := i.isLt; omega⟩ = τ i - η i) ∧
      (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + (r + 1) ≤ i.val →
        ν i = μ i) ∧
      letI := γ.action
      letI := compactPieriTensorCoaction δ d
      ∃ (f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (r + 1))
        (Fin γ.dim → ℂ) ((Fin δ.dim → ℂ) ⊗[ℂ] symmetricMatrices (Fin (r + 1))))
        (u : Fin γ.dim → ℂ), movingLineTensorEvaluation S φ (f u) ≠ 0 := by
  obtain ⟨w, ξ, hw, hφw, hpar⟩ := exists_detected_weight_of_trivialLine_sign δ η hδ φ hφ a m hsign
  obtain ⟨γ, τ, hγ, hτ, hstrip, f, u, hu⟩ := exists_trivialLine_detecting_compactType
    δ η hδ (m + 1 : ℕ) hcap d hd S a ha φ w ξ hw hφw hpar
  have hτ' (i : Fin (r + 1)) : τ i ≤ (p - retainedNegativeCount μ p : ℕ) + 2 := by
    have hi := hstrip.2.1 (Fin.zero_le i)
    rw [hm] at hτ
    push_cast at hτ
    omega
  obtain ⟨ν, hν, hshift, hout⟩ := plateau_restore_horizontalTwoStrip μ hμ hp η τ hstrip hτ' hlen hη
  exact ⟨γ, τ, ν, hγ, hτ, hstrip, hν, hshift, hout, f, u, hu⟩

end ClassicalFPP.SectionFour
