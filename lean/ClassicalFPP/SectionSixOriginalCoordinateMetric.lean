import ClassicalFPP.SectionSixOriginalInvariantGram
import ClassicalFPP.SectionSixRankTwoMetric

/-! The original coordinate metric and transfer of finite chamber projections. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def realCoordinateBasis {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (f : Fin n ≃ I) :
    Basis (Fin n) ℝ (I → ℝ) := (Pi.basisFun ℝ I).reindex f.symm

theorem realCoordinateBasis_apply {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (i : Fin n) : realCoordinateBasis f i = Pi.single (f i) 1 := by
  simp only [realCoordinateBasis, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]

section Metric
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] (e : Basis I ℂ V)

theorem realCoordinateWeightMap_single (p : I) :
    realCoordinateWeightMap e (Pi.single p 1) = e p := by
  apply e.equivFun.injective
  rw [realCoordinateWeightMap_coordinates]
  funext q
  by_cases hpq : p = q <;> simp [Basis.equivFun_self, Pi.single_apply, hpq, eq_comm]

theorem real_coordinate_form_on_basis (B : LinearMap.BilinForm ℝ V)
    {n : ℕ} (f : Fin n ≃ I) (i j : Fin n) :
    (B.compl₁₂ (realCoordinateWeightMap e) (realCoordinateWeightMap e))
      (realCoordinateBasis f i) (realCoordinateBasis f j) = B (e (f i)) (e (f j)) := by
  change B (realCoordinateWeightMap e (realCoordinateBasis f i))
    (realCoordinateWeightMap e (realCoordinateBasis f j)) = _
  rw [realCoordinateBasis_apply, realCoordinateBasis_apply,
    realCoordinateWeightMap_single, realCoordinateWeightMap_single]

theorem real_coordinate_form_eq_scalar_of_basis_gram (B : LinearMap.BilinForm ℝ V)
    {n : ℕ} (f : Fin n ≃ I) (c : ℝ)
    (hgram : ∀ p q, B (e p) (e q) = if p = q then c else 0) :
    B.compl₁₂ (realCoordinateWeightMap e) (realCoordinateWeightMap e) =
      c • orthogonalCoordinateForm (realCoordinateBasis f) := by
  apply bilinearForm_eq_coordinateForm_of_basis
  intro i j
  change B (realCoordinateWeightMap e (realCoordinateBasis f i))
    (realCoordinateWeightMap e (realCoordinateBasis f j)) = _
  rw [realCoordinateBasis_apply, realCoordinateBasis_apply,
    realCoordinateWeightMap_single, realCoordinateWeightMap_single]
  simpa only [f.injective.eq_iff] using hgram (f i) (f j)

end Metric

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

theorem signatureCoordinateWeightForm_basis {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (i j : Fin n) :
    signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD
      (realCoordinateBasis f i) (realCoordinateBasis f j) =
        D.weightForm (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD (f i))
          (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD (f j)) := by
  exact real_coordinate_form_on_basis
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) D.weightForm f i j

include C in
theorem signatureCoordinateWeightForm_diagonal_eq (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (i j : Fin n) :
    signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD
        (realCoordinateBasis f i) (realCoordinateBasis f i) =
      signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD
        (realCoordinateBasis f j) (realCoordinateBasis f j) := by
  exact (signatureCoordinateWeightForm_basis P hθ D hD f i i).trans
    ((signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ (f i) (f j)).trans
      (signatureCoordinateWeightForm_basis P hθ D hD f j j).symm)

include C in
theorem signatureCoordinateWeightForm_scalar (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) :
    ∃ c : ℝ, 0 < c ∧ signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD =
      c • orthogonalCoordinateForm (realCoordinateBasis f) := by
  obtain ⟨c, hc, hgram⟩ := signature_compact_weightForm_scalar_gram P hθ D Q C hD hε hδ hcase
  exact ⟨c, hc, real_coordinate_form_eq_scalar_of_basis_gram
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) D.weightForm f c hgram⟩

include C in
theorem signatureCoordinateWeightForm_classification (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) :
    (ε = 0 ∧ δ = 0 ∧ a + b = 2) ∨
      ∃ c : ℝ, 0 < c ∧ signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD =
        c • orthogonalCoordinateForm (realCoordinateBasis f) := by
  rcases signature_compact_weightForm_gram_classification P hθ D Q C hD hε hδ with hex | ⟨c, hc, hgram⟩
  · exact Or.inl hex
  · exact Or.inr ⟨c, hc, real_coordinate_form_eq_scalar_of_basis_gram
      (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) D.weightForm f c hgram⟩

include C in
theorem signatureCoordinateWeightForm_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (roots : Finset (Fin a ⊕ Fin b → ℝ))
    (ν target : Fin a ⊕ Fin b → ℝ)
    (hproj : IsOrthogonalRootProjection (realCoordinateBasis f) roots ν target) :
    IsBilinearRootProjection
      (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD) roots ν target := by
  obtain ⟨c, hc, hform⟩ := signatureCoordinateWeightForm_scalar P hθ D Q C hD hε hδ hcase f
  exact bilinearRootProjection_of_scaled_coordinateForm (realCoordinateBasis f) _ c hc hform roots ν target hproj

include C in
theorem signatureCoordinateWeightForm_rank_two_positive_components (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (f : Fin 2 ≃ Fin a ⊕ Fin b) :
    let G := signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD
    let e := realCoordinateBasis f
    0 < G (e 0) (e 0) + G (e 0) (e 1) ∧ 0 < G (e 0) (e 0) - G (e 0) (e 1) := by
  exact rank_two_positive_coefficients _
    (signatureCoordinateWeightForm_symmetric (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
    (realCoordinateBasis f) (signatureCoordinateWeightForm_diagonal_eq P hθ D Q C hD hε hδ f 1 0)
    (signatureCoordinateWeightForm_positive (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)

include C in
theorem signatureCoordinateWeightForm_rank_two_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (f : Fin 2 ≃ Fin a ⊕ Fin b) (ν target : Fin a ⊕ Fin b → ℝ)
    (hproj : IsOrthogonalRootProjection (realCoordinateBasis f)
      (orthogonalPositiveLongRoots (realCoordinateBasis f)) ν target) :
    IsBilinearRootProjection
      (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
      (orthogonalPositiveLongRoots (realCoordinateBasis f)) ν target := by
  exact rank_two_rootProjection_of_positive_form _
    (signatureCoordinateWeightForm_symmetric (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
    (realCoordinateBasis f) (signatureCoordinateWeightForm_diagonal_eq P hθ D Q C hD hε hδ f 1 0)
    (signatureCoordinateWeightForm_positive (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD) ν target hproj

end ClassicalFPP.SectionSix
