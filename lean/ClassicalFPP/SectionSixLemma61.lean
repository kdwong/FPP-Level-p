import ClassicalFPP.SectionSixOriginalContentFormula
import ClassicalFPP.SectionSixContentBoundaries

/-! Lemma 6.1 on the original Cartan, including the extra real coordinate. -/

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


local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

/-- Lemma 6.1. With the full chamber chosen to contain the shifted
compact highest weight, the projection has the following coordinates.
The common lattice translation t may in particular be zero or one half. -/
theorem lemma61_contents
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    let c := Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t)
    let la := realCoordinateWeightMap (basis₀) c
    C.IsLambdaA μ la ∧
      (∀ i, (basis₁).repr (la.comp C.projectCompact) (.inl i) = (c i : ℂ)) ∧
      (∀ z, (basis₁).repr (la.comp C.projectCompact) (.inr z) = 0) ∧
      (∀ i j : Fin a, i.val + 1 = j.val → 1 < c (.inl i) - c (.inl j) → α j < α i) ∧
      (∀ i j : Fin b, i.val + 1 = j.val → 1 < c (.inr i) - c (.inr j) → β j < β i) ∧
      ∀ i, 0 < c i →
        unitaryRawContent (sites α β ε δ) (Sum.elim (site α ε) (site β δ) i) + t =
          c i + ((a : ℝ) + b - 1 + ε + δ) / 2 := by
  intro c la
  have hc : c = fun u ↦ content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t)
      (Sum.elim (site α ε) (site β δ) u) := by
    funext u
    cases u with
    | inl i => rfl
    | inr j => exact rowContent_swap α β ε δ t j
  obtain ⟨hp, hz⟩ := signature_original_full_weight_extension_coordinates
    (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD la
  refine ⟨?_, fun i ↦ (hp i).trans (realCoordinateWeightMap_coefficients _ _ i),
    hz, fun _ _ hij hg ↦ rowContent_strict_boundary (β := β) (ε := ε) (δ := δ) (t := t) hα hij hg,
    fun _ _ hij hg ↦ rowContent_strict_boundary (β := α) (ε := δ) (δ := ε) (t := t) hβ hij hg, ?_⟩
  · dsimp only [la]
    rw [hc]
    simpa only [Nat.cast_add] using signature_original_content_lambdaA P hθ D Q C hD
      hε hδ hpos μ hα hβ t ht hμI hμK hdom
  · rw [hc]
    exact fun i ↦ unitary_positive_content α β ε δ t _

end ClassicalFPP.SectionSix
