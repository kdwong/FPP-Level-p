import ClassicalFPP.SectionSixOriginalCoordinateRho
import ClassicalFPP.SectionSixSignedSiteProjection

/-! The original content formula in the compact chambers with short roots. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem signature_restricted_short_flag_nonempty {ε δ : ℕ}
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hshort : 0 < ε + δ) :
    Nonempty (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) := by
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl
  · omega
  · exact ⟨.inl 0⟩
  · exact ⟨.inl 0⟩
  · exact ⟨.inr (0, 0)⟩

theorem signature_short_metric_case {a b ε δ : ℕ}
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hshort : 0 < ε + δ) :
    (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1 := by
  have he : ε = 0 ∨ ε = 1 := by omega
  have hd : δ = 0 ∨ δ = 1 := by omega
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all <;> omega

section Cartan
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

theorem bottomLayer_isLambdaA_of_subsingleton_weight [Subsingleton C.Weight] (μ target : C.Weight) :
    C.IsLambdaA μ target := by
  have hd (x : C.Weight) : C.Dominant (fun _ ↦ True) x := by
    rw [Subsingleton.elim x 0]
    refine ⟨?_, ?_⟩
    · intro T Y _
      rfl
    · intro α _ _
      simp
  refine ⟨hd _, hd _, ?_⟩
  intro ν _
  rw [Subsingleton.elim ν target]

theorem bottomLayer_short_long_content_lambdaA {p q ε δ : ℕ}
    (ec : Basis (Fin p ⊕ Fin q) ℂ C.Weight) (rootCoord : Q.C.h.root → Fin p ⊕ Fin q → ℝ)
    (hW : ∀ x, C.IsRealWeight (realCoordinateWeightMap ec x))
    (hroot : ∀ α, realCoordinateWeightMap ec (rootCoord α) = C.root α)
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, realCoordinateWeightMap ec x = μ)
    {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    (κ t : ℝ) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hdim : 0 < p + q)
    (μ : C.Weight)
    (hshift : μ + (2 : ℂ) • D.rho = realCoordinateWeightMap ec
      (fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t))
    (hdom : C.Dominant (fun _ ↦ True) (μ + (2 : ℂ) • D.rho)) :
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    (∃ f : Fin (p + q) ≃ Fin p ⊕ Fin q,
      let r := signedRealCoordinateBasis f (fun u ↦ decide (η (ec u) < 0))
      positiveCoordinateRoots Q.C.rootBase.IsPos rootCoord =
        orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r ∧
      coordinateRootHalfSum Q.C.rootBase.IsPos rootCoord =
        r.equivFun.symm (fun i ↦ (((p + q - (i.val + 1) : ℕ) : ℝ) + κ))) →
    (∀ f : Fin (p + q) ≃ Fin p ⊕ Fin q,
      ∃ c : ℝ, 0 < c ∧ D.weightForm.compl₁₂ (realCoordinateWeightMap ec) (realCoordinateWeightMap ec) =
        c • orthogonalCoordinateForm (signedRealCoordinateBasis f (fun u ↦ decide (η (ec u) < 0)))) →
    C.IsLambdaA μ (realCoordinateWeightMap ec
      (fun u ↦ content (sites α β ε δ) (κ - t) (Sum.elim (site α ε) (site β δ) u))) := by
  intro η hord hmetric
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  rw [hn] at hord hmetric
  obtain ⟨f, hroots, hρ⟩ := hord
  obtain ⟨c, hc, hB⟩ := hmetric f
  let v := fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t
  have hd := (bottomLayer_dominant_iff_coordinate_roots C (realCoordinateWeightMap ec) rootCoord hW hroot v).mp
    (hshift ▸ hdom)
  rw [hroots] at hd
  have hp := signed_sites_short_long_content_projection (ε := ε) (δ := δ) hα hβ f
    (fun u ↦ decide (η (ec u) < 0))
    (D.weightForm.compl₁₂ (realCoordinateWeightMap ec) (realCoordinateWeightMap ec)) c κ t hc hκ ht hB hd
  rw [← hroots, ← hρ] at hp
  exact bottomLayer_isLambdaA_of_coordinate_projection C (realCoordinateWeightMap ec) rootCoord
    hW hroot hsurj μ v _ hshift hdom hp

end Cartan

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

theorem signature_original_short_long_content_lambdaA_of_rank_pos
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hshort : 0 < ε + δ) (hdim : 0 < a + b)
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
  apply bottomLayer_short_long_content_lambdaA C
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signature_isRealWeight_realCoordinateWeightMap (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)
    (fun ν hν ↦ (signature_isRealWeight_iff_exists_real_coordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD ν).mp hν) hα hβ (((ε + δ : ℕ) : ℝ) / 2) t (by positivity) ht hdim μ
    (signature_original_shifted_weight_translated_sites P D hθ hD hpos hε hδ μ α β t hμI hμK) hdom
  · have hh := signature_original_ordered_coordinate_roots_rho P hθ D Q C hD hε hδ
    simpa only [signaturePositiveRootCoordinates, signatureRestrictedRhoCoordinates,
      if_pos (signature_restricted_short_flag_nonempty hε hδ hshort)] using hh
  · intro f
    exact signatureCoordinateWeightForm_signed_scalar P hθ D Q C hD hε hδ
      (signature_short_metric_case hε hδ hshort) f _

theorem signature_original_short_long_content_lambdaA
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hshort : 0 < ε + δ)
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
  by_cases hdim : 0 < a + b
  · exact signature_original_short_long_content_lambdaA_of_rank_pos P hθ D Q C hD
      hε hδ hshort hdim hpos μ hα hβ t ht hμI hμK hdom
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    letI : Subsingleton C.Weight := Function.Injective.subsingleton
      (signatureChosenCompactDualBasis (Fin ε) (Fin 0) (Fin δ) (Fin 0) P D hθ hD).equivFun.injective
    exact bottomLayer_isLambdaA_of_subsingleton_weight C μ _

end Signature
end ClassicalFPP.SectionSix
