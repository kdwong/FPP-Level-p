import ClassicalFPP.SectionSixCompactRoots

/-! The original compact-root half-sum as a finite sum of matrix weights. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def compactMatrixRootWeights {H J : Type*} [AddCommGroup H] [Module ℂ H]
    [Fintype J] [DecidableEq J] (opp : J → J) (c : J → Bool) (w : J → Module.Dual ℂ H) :
    Finset (Module.Dual ℂ H) := by
  classical
  exact (Finset.univ.filter (fun p : J × J ↦
    c p.1 = c p.2 ∧ p.1 ≠ opp p.2 ∧ w p.1 - w p.2 ≠ 0)).image
      (fun p ↦ w p.1 - w p.2)

section Roots

variable {M J : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  [Fintype J] [DecidableEq J]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
  (opp : J → J) (ho : Function.Involutive opp) (c : J → Bool)
  (F : M →ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  (hFinj : Function.Injective F) (w : J → Module.Dual ℂ h)
  (hdiag : ∀ T : h, (F T.val).val = Matrix.diagonal (fun i ↦ w i T))
  (hfixed : ∀ X : M, matrixTheta c (F X).val = (F X).val)
  (hlift : ∀ i j, c i = c j → ∃ X : M, F X = orthogonalPairingRootVector opp ho i j)

theorem cartanRoot_toLinear_injective :
    Function.Injective (fun α : h.root ↦ α.val.toLinear) := by
  intro α β he
  apply Subtype.ext
  apply Weight.ext
  intro T
  exact LinearMap.congr_fun he T

include hFinj hdiag hfixed hlift in
theorem compactRoot_finset_eq_matrix_weights :
    Finset.univ.image (fun α : h.root ↦ α.val.toLinear) = compactMatrixRootWeights opp c w := by
  classical
  ext ν
  constructor
  · rintro hν
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hν
    obtain ⟨i, j, hc, hop, hne, he⟩ :=
      compactRoot_matrix_entries h opp ho c F hFinj w hdiag hfixed α
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hop, hne⟩,
      he.symm⟩
  · intro hν
    obtain ⟨⟨i, j⟩, hp, he⟩ := Finset.mem_image.mp hν
    obtain ⟨_, hc, hop, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨α, hα⟩ := compactRoot_of_matrix_unit h opp ho c F hFinj w hdiag hlift i j hc hop hne
    exact Finset.mem_image.mpr ⟨α, Finset.mem_univ _, hα.trans he⟩

include hFinj hdiag hfixed hlift in
theorem compactRoot_positive_finset_eq_matrix_weights (T : h) :
    ((Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re)).image
      (fun α ↦ α.val.toLinear)) =
        (compactMatrixRootWeights opp c w).filter (fun ν ↦ 0 < (ν T).re) := by
  classical
  have he := congrArg (fun s : Finset (Module.Dual ℂ h) ↦ s.filter (fun ν ↦ 0 < (ν T).re))
    (compactRoot_finset_eq_matrix_weights h opp ho c F hFinj w hdiag hfixed hlift)
  rw [Finset.filter_image] at he
  exact he

include hFinj hdiag hfixed hlift in
theorem compactCartan_halfSum_eq_matrix_sum (T : h) :
    (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re),
      α.val.toLinear =
        (1 / 2 : ℂ) • ∑ ν ∈ (compactMatrixRootWeights opp c w).filter
          (fun ν ↦ 0 < (ν T).re), ν := by
  classical
  rw [← compactRoot_positive_finset_eq_matrix_weights h opp ho c F hFinj w hdiag hfixed hlift T]
  rw [Finset.sum_image (fun α _ β _ he ↦ cartanRoot_toLinear_injective h he)]

end Roots

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)

theorem signature_compact_rho_eq_matrix_sum
    (hθ : P.theta = signatureRealCartan E I F K)
    (w : OrthogonalCompactIndex E I F K → Module.Dual ℂ D.h)
    (hdiag : ∀ T : D.h, (signatureCompactLieHom E I F K P T.val).val =
      Matrix.diagonal (fun i ↦ w i T)) :
    D.rho = (1 / 2 : ℂ) • ∑ ν ∈
      (compactMatrixRootWeights (orthogonalCompactOpposite E I F K)
        (orthogonalRowColor E I F K) w).filter (fun ν ↦ 0 < (ν D.positiveElement).re), ν := by
  exact compactCartan_halfSum_eq_matrix_sum D.h _ (orthogonalCompactOpposite_involutive E I F K) _
    (signatureCompactLieHom E I F K P) (signatureCompactLieHom_injective E I F K P) w hdiag
    (signatureCompactLieHom_theta E I F K P hθ) (signatureCompact_rootVector_lift E I F K P hθ)
    D.positiveElement

end ClassicalFPP.SectionSix
