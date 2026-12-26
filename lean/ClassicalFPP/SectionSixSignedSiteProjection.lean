import ClassicalFPP.SectionSixSignedWeightCoordinates

/-! The contents projection for nonnegative sites in a signed compact chamber. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem signed_sites_short_long_content_projection
    {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (f : Fin (n + 1) ≃ Fin p ⊕ Fin q) (s : Fin p ⊕ Fin q → Bool)
    (B : LinearMap.BilinForm ℝ (Fin p ⊕ Fin q → ℝ)) (c κ t : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    let r := signedRealCoordinateBasis f s
    let b : Fin p ⊕ Fin q → ℕ := Sum.elim (site α ε) (site β δ)
    let v := fun u ↦ (b u : ℝ) + t
    B = c • orthogonalCoordinateForm r →
    (∀ γ ∈ orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r, 0 ≤ B v γ) →
    IsBilinearRootProjection B (orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r)
      (v - r.equivFun.symm (fun i ↦ (((n + 1 - (i.val + 1) : ℕ) : ℝ) + κ)))
      (fun u ↦ content (sites α β ε δ) (κ - t) (b u)) := by
  intro r b v hB hdom
  have hv : ∀ u, 0 ≤ v u := fun u ↦ add_nonneg (Nat.cast_nonneg (b u)) ht
  have hd : ∀ γ ∈ orthogonalPositiveShortRoots r ∪ orthogonalPositiveLongRoots r,
      0 ≤ orthogonalWeightFunctional r (r.equivFun v) γ := by
    intro γ hγ
    have h := hdom γ hγ
    rw [hB] at h
    change 0 ≤ c * orthogonalWeightFunctional r (r.equivFun v) γ at h
    nlinarith
  obtain ⟨hanti, hn⟩ := (orthogonal_short_long_chamber_iff r (r.equivFun v)).mp
    (by simpa only [Finset.mem_union] using hd)
  have hcoords := signed_nonnegative_coefficients_eq f s v hv hn
  have hsort : Antitone (fun i ↦ b (f i)) := by
    intro i j hij
    have h := hanti hij
    change r.repr v j ≤ r.repr v i at h
    rw [hcoords j, hcoords i] at h
    have hh : (b (f j) : ℝ) ≤ (b (f i) : ℝ) := by dsimp [v] at h; linarith
    exact_mod_cast hh
  have hsource : r.equivFun.symm (fun i ↦ (b (f i) : ℝ) + t) = v := by
    apply r.equivFun.injective
    funext i
    rw [LinearEquiv.apply_symm_apply]
    exact (hcoords i).symm
  have hρ : orthogonalLongRho r + r.equivFun.symm (fun _ ↦ κ) =
      r.equivFun.symm (fun i ↦ (((n + 1 - (i.val + 1) : ℕ) : ℝ) + κ)) := by
    apply r.equivFun.injective
    funext i
    simp only [map_add, LinearEquiv.apply_symm_apply, Pi.add_apply, orthogonalLongRho_coordinates]
  have htarget := signed_content_reconstruction f s b (sites α β ε δ) κ t hκ ht hn
  classical
  have hp := content_projection_with_restricted_rho (ε := ε) (δ := δ) hα hβ f hsort κ t r
  dsimp only at hp
  rw [hsource, hρ, htarget] at hp
  have hpb := bilinearRootProjection_of_scaled_coordinateForm r B c hc hB _ _ _ hp
  simpa only [IsBilinearRootProjection, Finset.mem_union] using hpb

end ClassicalFPP.SectionSix
