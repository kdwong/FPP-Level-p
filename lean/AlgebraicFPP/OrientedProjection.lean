import AlgebraicFPP.OrientedCartan
import AlgebraicFPP.OrientedShift
import ClassicalFPP.SectionSixLemma61

/-! Lemma 6.1 for a compact highest weight of either sign on
each terminal coordinate of type D. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 520000

namespace ClassicalFPP.SectionSix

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

theorem oriented_short_long_content (s : PlaneSigns a b ε δ)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hshort : 0 < ε + δ) (hdim : 0 < a + b)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))
        (fun u ↦ content (sites α β ε δ) (((ε + δ : ℕ) : ℝ) / 2 - t)
          (Sum.elim (site α ε) (site β δ) u))) := by
  rw [s.weightMap]
  apply bottomLayer_oriented_short_long_content_lambdaA C s.flip
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signature_isRealWeight_realCoordinateWeightMap (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)
    (fun ν hν ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD ν).mp hν) hα hβ (((ε + δ : ℕ) : ℝ) / 2) t (by positivity) ht hdim μ
    (oriented_shifted_weight P hθ D hD s hε hδ hpos μ α β t hμI hμK) hdom
  · have hh := signature_original_ordered_coordinate_roots_rho P hθ D Q C hD hε hδ
    simpa only [signaturePositiveRootCoordinates, signatureRestrictedRhoCoordinates,
      if_pos (signature_restricted_short_flag_nonempty hε hδ hshort)] using hh
  · intro f
    exact signatureCoordinateWeightForm_signed_scalar P hθ D Q C hD hε hδ
      (signature_short_metric_case hε hδ hshort) f _

end Signature

section Signature
variable {a b : ℕ} {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 0) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 0) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 0) (Fin b) P)

theorem oriented_even_even_content (s : PlaneSigns a b 0 0) (hdim : 0 < a + b)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 0) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (s.basis (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (s.basis (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD))
        (fun u ↦ content (sites α β 0 0) (-t) (Sum.elim (site α 0) (site β 0) u))) := by
  rw [s.weightMap]
  apply bottomLayer_oriented_even_even_content_lambdaA C s.flip
    (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signature_isRealWeight_realCoordinateWeightMap (Fin 0) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD (by decide) (by decide))
    (fun ν hν ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin 0) (Fin a) (Fin 0) (Fin b)
      P hθ D Q C hD ν).mp hν) hα hβ t ht hdim μ
    (oriented_shifted_weight P hθ D hD s (by decide) (by decide) hpos μ α β t hμI hμK) hdom
  · have hh := signature_original_ordered_coordinate_roots_rho P hθ D Q C hD (by decide) (by decide)
    have hflag : ¬ Nonempty (Fin ((0 + 0) % 2) ⊕ (Fin 0 × Fin 0)) := by
      rintro ⟨z | ⟨z, _⟩⟩ <;> exact Fin.elim0 z
    simpa only [signaturePositiveRootCoordinates, signatureRestrictedRhoCoordinates, if_neg hflag,
      Finset.empty_union, Nat.zero_add, Nat.cast_zero, zero_div, add_zero] using hh
  · intro n f s x hx
    exact signatureCoordinateWeightForm_signed_long_chamber P hθ D Q C hD (by decide) (by decide) f s x hx
  · intro n f s ν target hp
    exact signatureCoordinateWeightForm_signed_long_projection P hθ D Q C hD (by decide) (by decide) f s ν target hp

end Signature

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


/-- For either orientation the projection of the shifted weight
has the content of each site in the corresponding oriented basis. -/
theorem oriented_lemma61 (s : PlaneSigns a b ε δ)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (s.basis (basis₀)).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (s.basis (basis₀)).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    let c := Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t)
    C.IsLambdaA μ (realCoordinateWeightMap (s.basis (basis₀)) c) := by
  intro c
  have hc : c = fun u ↦ content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t)
      (Sum.elim (site α ε) (site β δ) u) := by
    funext u
    cases u with
    | inl i => rfl
    | inr j => exact rowContent_swap α β ε δ t j
  rw [hc]
  by_cases hdim : 0 < a + b
  · by_cases hshort : 0 < ε + δ
    · simpa only [Nat.cast_add] using
        oriented_short_long_content P hθ D Q C hD s hε hδ hshort hdim hpos μ hα hβ t ht hμI hμK hdom
    have he : ε = 0 := by omega
    have hd : δ = 0 := by omega
    subst ε
    subst δ
    simpa only [Nat.cast_zero,add_zero,zero_div,zero_sub] using
      oriented_even_even_content P hθ D Q C hD s hdim hpos μ hα hβ t ht hμI hμK hdom
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst a
  subst b
  letI : Subsingleton C.Weight := Function.Injective.subsingleton
    (signatureChosenCompactDualBasis (Fin ε) (Fin 0) (Fin δ) (Fin 0) P D hθ hD).equivFun.injective
  exact bottomLayer_isLambdaA_of_subsingleton_weight C μ _

end ClassicalFPP.SectionSix
