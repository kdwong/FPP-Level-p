import ClassicalFPP.SectionSixOriginalEvenEvenContents

/-! The original orthogonal content formula in every parity and compact rank. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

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

theorem signature_original_content_lambdaA
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
        (fun u ↦ content (sites α β ε δ) (((ε + δ : ℕ) : ℝ) / 2 - t)
          (Sum.elim (site α ε) (site β δ) u))) := by
  by_cases hshort : 0 < ε + δ
  · exact signature_original_short_long_content_lambdaA P hθ D Q C hD hε hδ hshort hpos μ hα hβ t ht hμI hμK hdom
  · have he : ε = 0 := by omega
    have hd : δ = 0 := by omega
    subst ε
    subst δ
    simpa only [Nat.zero_add, Nat.cast_zero, zero_div, zero_sub] using
      signature_original_even_even_content_lambdaA P hθ D Q C hD hpos μ hα hβ t ht hμI hμK hdom

theorem signature_original_real_content_lambdaA
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
        (fun u ↦ max 0 (realRawContent (translatedSites (sites α β ε δ) t) (((ε + δ : ℕ) : ℝ) / 2)
          (((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t)))) := by
  simpa only [realRawContent_translate, content] using
    signature_original_content_lambdaA P hθ D Q C hD hε hδ hpos μ hα hβ t ht hμI hμK hdom

end ClassicalFPP.SectionSix
