import AlgebraicFPP.OrientedSites
import ClassicalFPP.SectionSixOriginalContentFormula

/-! The two forms of the orthogonal projection in coordinates with
prescribed signs. The chamber is the one fixed by the ambient
positive system. -/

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

theorem bottomLayer_oriented_short_long_content_lambdaA {p q ε δ : ℕ}
    (d : Fin p ⊕ Fin q → Bool) (ec : Basis (Fin p ⊕ Fin q) ℂ C.Weight) (rootCoord : Q.C.h.root → Fin p ⊕ Fin q → ℝ)
    (hW : ∀ x, C.IsRealWeight (realCoordinateWeightMap ec x))
    (hroot : ∀ α, realCoordinateWeightMap ec (rootCoord α) = C.root α)
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, realCoordinateWeightMap ec x = μ)
    {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    (κ t : ℝ) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hdim : 0 < p + q)
    (μ : C.Weight)
    (hshift : μ + (2 : ℂ) • D.rho = realCoordinateWeightMap ec
      (flipBy d (fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t)))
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
      (flipBy d (fun u ↦ content (sites α β ε δ) (κ - t) (Sum.elim (site α ε) (site β δ) u)))) := by
  intro η hord hmetric
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  rw [hn] at hord hmetric
  obtain ⟨f, hroots, hρ⟩ := hord
  obtain ⟨c, hc, hB⟩ := hmetric f
  let v := flipBy d (fun u ↦ ((Sum.elim (site α ε) (site β δ) u : ℕ) : ℝ) + t)
  have hd := (bottomLayer_dominant_iff_coordinate_roots C (realCoordinateWeightMap ec) rootCoord hW hroot v).mp
    (hshift ▸ hdom)
  rw [hroots] at hd
  have hp := oriented_sites_short_long_content_projection (ε := ε) (δ := δ) hα hβ f
    (fun u ↦ decide (η (ec u) < 0)) d
    (D.weightForm.compl₁₂ (realCoordinateWeightMap ec) (realCoordinateWeightMap ec)) c κ t hc hκ ht hB hd
  rw [← hroots, ← hρ] at hp
  exact bottomLayer_isLambdaA_of_coordinate_projection C (realCoordinateWeightMap ec) rootCoord
    hW hroot hsurj μ v _ hshift hdom hp

theorem bottomLayer_oriented_even_even_content_lambdaA {p q : ℕ}
    (d : Fin p ⊕ Fin q → Bool) (ec : Basis (Fin p ⊕ Fin q) ℂ C.Weight) (rootCoord : Q.C.h.root → Fin p ⊕ Fin q → ℝ)
    (hW : ∀ x, C.IsRealWeight (realCoordinateWeightMap ec x))
    (hroot : ∀ α, realCoordinateWeightMap ec (rootCoord α) = C.root α)
    (hsurj : ∀ μ : C.Weight, C.IsRealWeight μ → ∃ x, realCoordinateWeightMap ec x = μ)
    {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    (t : ℝ) (ht : 0 ≤ t) (hdim : 0 < p + q) (μ : C.Weight)
    (hshift : μ + (2 : ℂ) • D.rho = realCoordinateWeightMap ec
      (flipBy d (fun u ↦ ((Sum.elim (site α 0) (site β 0) u : ℕ) : ℝ) + t)))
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
      (flipBy d (fun u ↦ content (sites α β 0 0) (-t) (Sum.elim (site α 0) (site β 0) u)))) := by
  intro η G hord hchamber hprojection
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  rw [hn] at hord
  obtain ⟨f, hroots, hρ⟩ := hord
  obtain ⟨s', hlast, hnewroots, hnewrho⟩ := exists_signed_coordinates_last f
    (fun u ↦ decide (η (ec u) < 0)) (d (f (Fin.last n)))
  have hr : positiveCoordinateRoots Q.C.rootBase.IsPos rootCoord =
      orthogonalPositiveLongRoots (signedRealCoordinateBasis f s') := hroots.trans hnewroots.symm
  have hρ' : coordinateRootHalfSum Q.C.rootBase.IsPos rootCoord =
      orthogonalLongRho (signedRealCoordinateBasis f s') := by
    rw [hρ, coordinateVector_long_rho, ← hnewrho]
  let v := flipBy d (fun u ↦ ((Sum.elim (site α 0) (site β 0) u : ℕ) : ℝ) + t)
  have hd := (bottomLayer_dominant_iff_coordinate_roots C (realCoordinateWeightMap ec) rootCoord hW hroot v).mp
    (hshift ▸ hdom)
  rw [hr] at hd
  have hd' := hchamber f s' v hd
  have hp := oriented_sites_long_content_projection hα hβ f s' d hlast t ht hd'
  have hpb := hprojection f s' (v - orthogonalLongRho (signedRealCoordinateBasis f s')) _ hp
  rw [← hr, ← hρ'] at hpb
  exact bottomLayer_isLambdaA_of_coordinate_projection C (realCoordinateWeightMap ec) rootCoord
    hW hroot hsurj μ v _ hshift hdom hpb

end Cartan
end ClassicalFPP.SectionSix
