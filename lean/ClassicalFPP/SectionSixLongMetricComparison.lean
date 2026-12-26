import ClassicalFPP.SectionSixSignedCoordinateProjection

/-! The positive-long-root chamber and its projection for the original signed metric. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem long_chamber_of_scaled_coordinateForm {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V)
    (B : LinearMap.BilinForm ℝ V) (c : ℝ) (hc : 0 < c)
    (hB : B = c • orthogonalCoordinateForm e) (x : V)
    (hd : ∀ γ ∈ orthogonalPositiveLongRoots e, 0 ≤ B x γ) :
    ∀ i j, i < j → |e.equivFun x j| ≤ e.equivFun x i := by
  apply (orthogonal_long_chamber_iff e (e.equivFun x)).mp
  intro γ hγ
  have h := hd γ hγ
  rw [hB] at h
  change 0 ≤ c * orthogonalWeightFunctional e (e.equivFun x) γ at h
  nlinarith

theorem rank_two_long_chamber_of_positive_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hsym : B.IsSymm) (e : Basis (Fin 2) ℝ V)
    (hd : B (e 1) (e 1) = B (e 0) (e 0)) (hpos : ∀ x : V, x ≠ 0 → 0 < B x x)
    (x : V) (hx : ∀ γ ∈ orthogonalPositiveLongRoots e, 0 ≤ B x γ) :
    ∀ i j, i < j → |e.equivFun x j| ≤ e.equivFun x i := by
  obtain ⟨hu, hv⟩ := rank_two_positive_coefficients B hsym e hd hpos
  have h := (rank_two_bilinear_chamber B hsym e hd hu hv x).mp hx
  exact (orthogonal_long_chamber_iff e (e.equivFun x)).mp ((rank_two_coordinate_chamber e x).mpr h)

section Signature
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

include C in
theorem signatureCoordinateWeightForm_signed_long_chamber (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (s : Fin a ⊕ Fin b → Bool) (x : Fin a ⊕ Fin b → ℝ)
    (hx : ∀ γ ∈ orthogonalPositiveLongRoots (signedRealCoordinateBasis f s),
      0 ≤ signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD x γ) :
    ∀ i j, i < j → |(signedRealCoordinateBasis f s).repr x j| ≤ (signedRealCoordinateBasis f s).repr x i := by
  by_cases hn : n = 2
  · subst n
    apply rank_two_long_chamber_of_positive_form _
      (signatureCoordinateWeightForm_symmetric (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
      (signedRealCoordinateBasis f s) _
      (signatureCoordinateWeightForm_positive (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD) x hx
    rw [signedRealCoordinateBasis_diagonal, signedRealCoordinateBasis_diagonal]
    exact signatureCoordinateWeightForm_diagonal_eq P hθ D Q C hD hε hδ f 1 0
  · have hcard : n = a + b := by
      simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr f
    have hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1 := by omega
    obtain ⟨c, hc, hB⟩ := signatureCoordinateWeightForm_signed_scalar P hθ D Q C hD hε hδ hcase f s
    exact long_chamber_of_scaled_coordinateForm (signedRealCoordinateBasis f s) _ c hc hB x hx

include C in
theorem signatureCoordinateWeightForm_signed_long_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (s : Fin a ⊕ Fin b → Bool) (ν target : Fin a ⊕ Fin b → ℝ)
    (hp : IsOrthogonalRootProjection (signedRealCoordinateBasis f s)
      (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target) :
    IsBilinearRootProjection (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
      (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target := by
  by_cases hn : n = 2
  · subst n
    exact signatureCoordinateWeightForm_signed_rank_two_projection P hθ D Q C hD hε hδ f s ν target hp
  · have hcard : n = a + b := by
      simpa only [Fintype.card_fin, Fintype.card_sum] using Fintype.card_congr f
    have hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1 := by omega
    obtain ⟨c, hc, hB⟩ := signatureCoordinateWeightForm_signed_scalar P hθ D Q C hD hε hδ hcase f s
    exact bilinearRootProjection_of_scaled_coordinateForm (signedRealCoordinateBasis f s) _ c hc hB _ ν target hp

end Signature
end ClassicalFPP.SectionSix
