import ClassicalFPP.SectionFourCentralExteriorRational
import ClassicalFPP.RationalExteriorCharacters

/-! The prescribed fine character as an identity of original rational coactions. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]

theorem centralNativeCompactDefining_coact_basis (n : ℕ) (i : Fin n) :
    (centralNativeCompactDefining n).coact (Pi.basisFun ℂ (Fin n) i) =
      ∑ l : Fin n, Pi.basisFun ℂ (Fin n) l ⊗ₜ[ℂ]
        (compactUniversalCayleyMatrix n).toBlocks₂₂ l i := by
  change TensorProduct.map LinearMap.id (centralNativeCompactCoordinateEquiv n).toLinearMap
    (definingMatrixCoact (TauCeti.GeneralLinear.genericMatrix ℂ n)
      (Pi.basisFun ℂ (Fin n) i)) = _
  rw [definingMatrixCoact_basis, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  exact congrArg (fun M ↦ M l i) (centralNativeCompactCoordinateMatrix n)

theorem centralNativeCompactDefining_restrict_basis (n : ℕ)
    (φ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] B)
    (c : Fin n → B)
    (hφ : ((compactUniversalCayleyMatrix n).toBlocks₂₂).map φ = Matrix.diagonal c)
    (i : Fin n) :
    TensorProduct.map LinearMap.id φ.toLinearMap
      ((centralNativeCompactDefining n).coact (Pi.basisFun ℂ (Fin n) i)) =
        Pi.basisFun ℂ (Fin n) i ⊗ₜ[ℂ] c i := by
  rw [centralNativeCompactDefining_coact_basis, map_sum]
  have he (l : Fin n) : φ.toCoalgHom ((compactUniversalCayleyMatrix n).toBlocks₂₂ l i) =
      Matrix.diagonal c l i := congrArg (fun M ↦ M l i) hφ
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  calc
    _ = ∑ l : Fin n, Pi.basisFun ℂ (Fin n) l ⊗ₜ[ℂ] Matrix.diagonal c l i := by
      apply Finset.sum_congr rfl
      intro l _
      exact congrArg (fun z ↦ Pi.basisFun ℂ (Fin n) l ⊗ₜ[ℂ] z) (he l)
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [Matrix.diagonal_apply, hli]
      · simp

/-- The chosen highest exterior vector is a rational character vector for
every restriction whose defining matrix is the stated diagonal matrix. -/
theorem centralExteriorHighestVector_restrict_character {n k : ℕ} (hk : k ≤ n)
    (φ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] B)
    (c : Fin n → B)
    (hφ : ((compactUniversalCayleyMatrix n).toBlocks₂₂).map φ = Matrix.diagonal c) :
    TensorProduct.map LinearMap.id φ.toLinearMap
      ((centralNativeCompactExterior n k).coact (centralExteriorHighestVector hk)) =
        centralExteriorHighestVector hk ⊗ₜ[ℂ] ∏ i ∈ (centralExteriorSubset hk).val, c i := by
  rw [centralNativeCompactExterior, exteriorPowerComodule_corestrict]
  rw [centralExteriorHighestVector, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let f := Set.powersetCard.ofFinEmbEquiv.symm (centralExteriorSubset hk)
  have he := exteriorPowerComodule_ιMulti_of_character
    (letI := centralNativeCompactDefining n; Corestrict φ.toCoalgHom) k
    (fun a ↦ Pi.basisFun ℂ (Fin n) (f a)) (fun a ↦ c (f a))
    (fun a ↦ centralNativeCompactDefining_restrict_basis n φ c hφ (f a))
  have hS : Finset.univ.map f.toEmbedding = (centralExteriorSubset hk).val := by
    have h := congrArg Subtype.val
      (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply (centralExteriorSubset hk))
    simpa only [f, Set.powersetCard.ofFinEmbEquiv_apply,
      Set.powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.prod_map]
  exact he

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The prescribed highest compact type contains the stated rational
character after restriction; the nonzero character vector is constructed. -/
theorem original_compact_exterior_restrict_character {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (φ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) →ₐc[ℂ] B)
    (c : Fin (n + 1) → B)
    (hφ : ((compactUniversalCayleyMatrix (n + 1)).toBlocks₂₂).map φ = Matrix.diagonal c) :
    ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
      TensorProduct.map LinearMap.id φ.toLinearMap (δ.action.coact v) =
        v ⊗ₜ[ℂ] ∏ i ∈ (centralExteriorSubset hk).val, c i := by
  letI := δ.action
  letI := centralNativeCompactExterior (n + 1) k
  obtain ⟨f, hf, v, hv, hfv⟩ := original_compact_exterior_highest_rational_embedding hk δ hδ
  refine ⟨v, hv, ?_⟩
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := B) f.toLinearMap hf
  have hn := congrArg (TensorProduct.map LinearMap.id φ.toLinearMap) (f.map_coact_apply v)
  change TensorProduct.map LinearMap.id φ.toLinearMap
      (TensorProduct.map f.toLinearMap LinearMap.id (δ.action.coact v)) =
    TensorProduct.map LinearMap.id φ.toLinearMap
      ((centralNativeCompactExterior (n + 1) k).coact (f v)) at hn
  rw [hfv, centralExteriorHighestVector_restrict_character hk φ c hφ] at hn
  have hfv' : f.toLinearMap v = centralExteriorHighestVector hk := hfv
  simpa only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp,
    LinearMap.comp_id, TensorProduct.map_tmul, LinearMap.id_apply, hfv'] using hn

end ClassicalFPP.SectionFour
