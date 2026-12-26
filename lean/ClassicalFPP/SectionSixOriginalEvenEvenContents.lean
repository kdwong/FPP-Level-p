import ClassicalFPP.SectionSixOriginalShortLongContents
import ClassicalFPP.SectionSixTypeDSiteProjection
import ClassicalFPP.SectionSixLongMetricComparison

/-! The original content formula in even-even signature, including the type-D fork. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Cartan
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

theorem bottomLayer_even_even_content_lambdaA {p q : ℕ}
    (ec : Basis (Fin p ⊕ Fin q) ℂ C.Weight) (rootCoord : Q.C.h.root → Fin p ⊕ Fin q → ℝ)
    (hW : ∀ x, C.IsRealWeight (realCoordinateWeightMap ec x))
    (hroot : ∀ α, realCoordinateWeightMap ec (rootCoord α) = C.root α)
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, realCoordinateWeightMap ec x = μ)
    {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t) (hdim : 0 < p + q) (μ : C.Weight)
    (hshift : μ + (2 : ℂ) • D.rho = realCoordinateWeightMap ec
      (fun u ↦ ((Sum.elim (site α 0) (site β 0) u : ℕ) : ℝ) + t))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    let G := D.weightForm.compl₁₂ (realCoordinateWeightMap ec) (realCoordinateWeightMap ec)
    (∃ f : Fin (p + q) ≃ Fin p ⊕ Fin q,
      let r := signedRealCoordinateBasis f (fun u ↦ decide (η (ec u) < 0))
      positiveCoordinateRoots Q.C.rootBase.IsPos rootCoord = orthogonalPositiveLongRoots r ∧
      coordinateRootHalfSum Q.C.rootBase.IsPos rootCoord =
        r.equivFun.symm (fun i ↦ ((p + q - (i.val + 1) : ℕ) : ℝ))) →
    (∀ {n : ℕ} (f : Fin n ≃ Fin p ⊕ Fin q) (s : Fin p ⊕ Fin q → Bool) (x : Fin p ⊕ Fin q → ℝ),
      (∀ γ ∈ orthogonalPositiveLongRoots (signedRealCoordinateBasis f s), 0 ≤ G x γ) →
        ∀ i j, i < j → |(signedRealCoordinateBasis f s).repr x j| ≤ (signedRealCoordinateBasis f s).repr x i) →
    (∀ {n : ℕ} (f : Fin n ≃ Fin p ⊕ Fin q) (s : Fin p ⊕ Fin q → Bool) (ν target : Fin p ⊕ Fin q → ℝ),
      IsOrthogonalRootProjection (signedRealCoordinateBasis f s)
        (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target →
      IsBilinearRootProjection G (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target) →
    C.IsLambdaA μ (realCoordinateWeightMap ec
      (fun u ↦ content (sites α β 0 0) (-t) (Sum.elim (site α 0) (site β 0) u))) := by
  intro η G hord hchamber hprojection
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  rw [hn] at hord
  obtain ⟨f, hroots, hρ⟩ := hord
  obtain ⟨s', hlast, hnewroots, hnewrho⟩ := exists_signed_coordinates_nonnegative_last f
    (fun u ↦ decide (η (ec u) < 0))
  have hr : positiveCoordinateRoots Q.C.rootBase.IsPos rootCoord =
      orthogonalPositiveLongRoots (signedRealCoordinateBasis f s') := hroots.trans hnewroots.symm
  have hρ' : coordinateRootHalfSum Q.C.rootBase.IsPos rootCoord =
      orthogonalLongRho (signedRealCoordinateBasis f s') := by
    rw [hρ, coordinateVector_long_rho, ← hnewrho]
  let v := fun u ↦ ((Sum.elim (site α 0) (site β 0) u : ℕ) : ℝ) + t
  have hd := (bottomLayer_dominant_iff_coordinate_roots C (realCoordinateWeightMap ec) rootCoord hW hroot v).mp
    (hshift ▸ hdom)
  rw [hr] at hd
  have hd' := hchamber f s' v hd
  have hp := signed_sites_long_content_projection hα hβ f s' hlast t ht hd'
  have hpb := hprojection f s' (v - orthogonalLongRho (signedRealCoordinateBasis f s')) _ hp
  rw [← hr, ← hρ'] at hpb
  exact bottomLayer_isLambdaA_of_coordinate_projection C (realCoordinateWeightMap ec) rootCoord
    hW hroot hsurj μ v _ hshift hdom hpb

end Cartan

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

theorem signature_original_even_even_content_lambdaA_of_rank_pos (hdim : 0 < a + b)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 0) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)
        (fun u ↦ content (sites α β 0 0) (-t) (Sum.elim (site α 0) (site β 0) u))) := by
  apply bottomLayer_even_even_content_lambdaA C
    (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signature_isRealWeight_realCoordinateWeightMap (Fin 0) (Fin a) (Fin 0) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD (by decide) (by decide))
    (fun ν hν ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin 0) (Fin a) (Fin 0) (Fin b)
      P hθ D Q C hD ν).mp hν) hα hβ t ht hdim μ
    (signature_original_shifted_weight_translated_sites P D hθ hD hpos (by decide) (by decide) μ α β t hμI hμK) hdom
  · have hh := signature_original_ordered_coordinate_roots_rho P hθ D Q C hD (by decide) (by decide)
    have hflag : ¬ Nonempty (Fin ((0 + 0) % 2) ⊕ (Fin 0 × Fin 0)) := by
      rintro ⟨z | ⟨z, _⟩⟩ <;> exact Fin.elim0 z
    simpa only [signaturePositiveRootCoordinates, signatureRestrictedRhoCoordinates, if_neg hflag,
      Finset.empty_union, Nat.zero_add, Nat.cast_zero, zero_div, add_zero] using hh
  · intro n f s x hx
    exact signatureCoordinateWeightForm_signed_long_chamber P hθ D Q C hD (by decide) (by decide) f s x hx
  · intro n f s ν target hp
    exact signatureCoordinateWeightForm_signed_long_projection P hθ D Q C hD (by decide) (by decide) f s ν target hp

theorem signature_original_even_even_content_lambdaA
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 0) P D hθ hD)
    (μ : C.Weight) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    C.IsLambdaA μ
      (realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 0) (Fin b) P D hθ hD)
        (fun u ↦ content (sites α β 0 0) (-t) (Sum.elim (site α 0) (site β 0) u))) := by
  by_cases hdim : 0 < a + b
  · exact signature_original_even_even_content_lambdaA_of_rank_pos P hθ D Q C hD hdim hpos μ hα hβ t ht hμI hμK hdom
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    letI : Subsingleton C.Weight := Function.Injective.subsingleton
      (signatureChosenCompactDualBasis (Fin 0) (Fin 0) (Fin 0) (Fin 0) P D hθ hD).equivFun.injective
    exact bottomLayer_isLambdaA_of_subsingleton_weight C μ _

end Signature
end ClassicalFPP.SectionSix
