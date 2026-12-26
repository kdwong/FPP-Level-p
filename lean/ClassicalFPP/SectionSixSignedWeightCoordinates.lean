import ClassicalFPP.SectionSixSignedCoordinateProjection
import ClassicalFPP.SectionSixOriginalCompactSites

/-! Signed coefficients of the original shifted sites and their contents. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem realCoordinateBasis_coefficients {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (x : I → ℝ) (i : Fin n) : (realCoordinateBasis f).repr x i = x (f i) := by
  simp [realCoordinateBasis, Basis.repr_reindex_apply]

theorem signedRealCoordinateBasis_coefficients {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s : I → Bool) (x : I → ℝ) (i : Fin n) :
    (signedRealCoordinateBasis f s).repr x i = if s (f i) then -x (f i) else x (f i) := by
  cases hi : s (f i) <;>
    simp [signedRealCoordinateBasis, Basis.repr_unitsSMul, hi, Units.smul_def, realCoordinateBasis_coefficients]

theorem nonnegativeHeightBasis_coefficients {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : Basis I ℂ V) (η : V →+ ℝ) (μ : V) (i : I) :
    (nonnegativeHeightBasis e η).repr μ i = if η (e i) < 0 then -e.repr μ i else e.repr μ i := by
  by_cases hi : η (e i) < 0 <;> simp [nonnegativeHeightBasis, Basis.repr_unitsSMul, hi, Units.smul_def]

theorem eq_realCoordinateWeightMap_of_coefficients {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis I ℂ V) (μ : V) (x : I → ℝ) (hμ : ∀ i, e.repr μ i = (x i : ℂ)) :
    μ = realCoordinateWeightMap e x := by
  apply e.equivFun.injective
  funext i
  change e.repr μ i = e.repr (realCoordinateWeightMap e x) i
  rw [realCoordinateWeightMap_coefficients, hμ]

theorem linearMap_equivFun_symm_sum {I V W : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis I ℝ V) (A : V →ₗ[ℝ] W) (t : I → ℝ) :
    A (e.equivFun.symm t) = ∑ i, t i • A (e i) := by
  calc
    A (e.equivFun.symm t) = A (∑ i, t i • e i) := by
      congr 1
      simpa only [LinearEquiv.apply_symm_apply] using (e.sum_equivFun (e.equivFun.symm t)).symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

theorem realCoordinateWeightMap_signed_expansion {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis I ℂ V) (η : V →+ ℝ) {n : ℕ} (f : Fin n ≃ I) (t : Fin n → ℝ) :
    realCoordinateWeightMap e
      ((signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))).equivFun.symm t) =
        ∑ i, (t i : ℂ) • nonnegativeHeightBasis e η (f i) := by
  rw [linearMap_equivFun_symm_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [realCoordinateWeightMap_signed_basis]
  exact (IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (t i)
    (nonnegativeHeightBasis e η (f i))).symm

theorem signed_nonnegative_coefficients_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s : I → Bool) (x : I → ℝ) (hx : ∀ p, 0 ≤ x p)
    (hs : ∀ i, 0 ≤ (signedRealCoordinateBasis f s).repr x i) :
    ∀ i, (signedRealCoordinateBasis f s).repr x i = x (f i) := by
  intro i
  rw [signedRealCoordinateBasis_coefficients]
  cases hi : s (f i)
  · rfl
  · have h := hs i
    rw [signedRealCoordinateBasis_coefficients, hi] at h
    have h0 := hx (f i)
    simp only [Bool.true_eq, if_true] at h ⊢
    linarith

theorem signed_content_reconstruction {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s : I → Bool) (b : I → ℕ) (S : Multiset ℕ) (κ t : ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hs : ∀ i, 0 ≤ (signedRealCoordinateBasis f s).repr (fun p ↦ (b p : ℝ) + t) i) :
    (signedRealCoordinateBasis f s).equivFun.symm (fun i ↦ content S (κ - t) (b (f i))) =
      fun p ↦ content S (κ - t) (b p) := by
  apply (signedRealCoordinateBasis f s).equivFun.injective
  funext i
  rw [LinearEquiv.apply_symm_apply]
  change content S (κ - t) (b (f i)) =
    (signedRealCoordinateBasis f s).repr (fun p ↦ content S (κ - t) (b p)) i
  rw [signedRealCoordinateBasis_coefficients]
  cases hi : s (f i)
  · rfl
  · have h := hs i
    rw [signedRealCoordinateBasis_coefficients, hi] at h
    have hb := Nat.cast_nonneg (α := ℝ) (b (f i))
    have hb0 : (b (f i) : ℝ) = 0 := by simp only [Bool.true_eq, if_true] at h; linarith
    have ht0 : t = 0 := by simp only [Bool.true_eq, if_true] at h; linarith
    have hbNat : b (f i) = 0 := by exact_mod_cast hb0
    simp [ht0, hbNat, content_zero S hκ]

theorem realTwoRow_sites_translate {a b ε δ : ℕ} (α : Weight a) (β : Weight b) (t : ℝ) :
    Sum.elim (realSite (fun i ↦ (α i : ℝ) + t) ε) (realSite (fun j ↦ (β j : ℝ) + t) δ) =
      (fun p ↦ ((Sum.elim (site α ε) (site β δ) p : ℕ) : ℝ) + t) := by
  funext p
  rcases p with i | j
  · exact realSite_translate α t i
  · exact realSite_translate β t j

section Signature
variable {a b ε δ : ℕ} {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hε : ε ≤ 1) (hδ : δ ≤ 1)

include hpos hε hδ in
theorem signature_original_shifted_weight_real_sites (μ : Module.Dual ℂ D.h)
    (α : Fin a → ℝ) (β : Fin b → ℝ)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (α i : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr j) =
      (β j : ℂ)) :
    μ + (2 : ℂ) • D.rho =
      realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
        (Sum.elim (realSite α ε) (realSite β δ)) := by
  have hc := signature_original_shifted_weight_eq_sites P D hθ hD hpos hε hδ μ α β hμI hμK
  apply eq_realCoordinateWeightMap_of_coefficients
  rintro (i | j)
  · exact hc.1 i
  · exact hc.2 j

include hpos hε hδ in
theorem signature_original_shifted_weight_translated_sites (μ : Module.Dual ℂ D.h)
    (α : Weight a) (β : Weight b) (t : ℝ)
    (hμI : ∀ i, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inl i) =
      (((α i : ℝ) + t : ℝ) : ℂ))
    (hμK : ∀ j, (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).repr μ (.inr j) =
      (((β j : ℝ) + t : ℝ) : ℂ)) :
    μ + (2 : ℂ) • D.rho =
      realCoordinateWeightMap (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
        (fun p ↦ ((Sum.elim (site α ε) (site β δ) p : ℕ) : ℝ) + t) := by
  simpa only [realTwoRow_sites_translate] using
    signature_original_shifted_weight_real_sites P D hθ hD hpos hε hδ μ
      (fun i ↦ (α i : ℝ) + t) (fun j ↦ (β j : ℝ) + t) hμI hμK

end Signature
end ClassicalFPP.SectionSix
