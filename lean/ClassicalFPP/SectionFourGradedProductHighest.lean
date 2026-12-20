import ClassicalFPP.SectionFourGradedHighestCriterion
import ClassicalFPP.SectionFourOriginalContentLocalHighest

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct BigOperators

set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "B₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- The tensor of the specified factor highest vectors is an actual
highest vector of the original compact Levi, after the actual rational
tensor isomorphism. The only comparisons assumed are the two defining
matrix submatrix identities and the prescribed Cartan coordinates. -/
theorem originalAdaptedCartan_product_highest
    {p q r : ℕ} (e : Fin n ≃ Fin (p + q) ⊕ Fin r)
    (f : (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
      compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr))) →ₐc[ℂ] B₀)
    (hpos : Monotone (fun i : Fin p ↦ e.symm (.inl (finSumFinEquiv (.inl i)))))
    (hneg : Antitone (fun i : Fin q ↦ e.symm (.inl (finSumFinEquiv (.inr i)))))
    (hrest : Monotone (fun i : Fin r ↦ e.symm (.inr i)))
    (hleft : ∀ Y : AlgebraicGroupLieAlgebra ℂ B₀,
      originalLeviNativeTangentMatrix (p + q) (c ∘ e.symm ∘ Sum.inl)
        (coordinateTangentMap (f.comp (productCoordinateInl
          (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl))
          (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))) Y) =
      (originalLeviNativeTangentMatrix n c Y).submatrix
        (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)))
    (hright : ∀ Y : AlgebraicGroupLieAlgebra ℂ B₀,
      originalLeviNativeTangentMatrix r (c ∘ e.symm ∘ Sum.inr)
        (coordinateTangentMap (f.comp (productCoordinateInr
          (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl))
          (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))) Y) =
      (originalLeviNativeTangentMatrix n c Y).submatrix
        (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)))
    (τ : CompactType (compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl)))
    (σ : CompactType (compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)))
    (θ : LeviCompactType B₀) (ξ : C.Weight)
    (α : Fin (p + q) → ℂ) (η : Fin r → ℂ)
    (hξleft : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) = α i)
    (hξright : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr i)) = η i)
    (v : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ)
    (hv : OriginalSignedBlockHighestVector (p := p) (q := q)
      (c ∘ e.symm ∘ Sum.inl) τ.action α v)
    (hw : OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action η w)
    (F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ))
    (hFinj : Function.Injective F)
    (hF : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action f).coact = θ.action.coact.comp F) :
    C.IsLeviHighestWeight θ ξ := by
  let A₁ := compactLeviCoordinateAlgebra (p + q) (c ∘ e.symm ∘ Sum.inl)
  let A₂ := compactLeviCoordinateAlgebra r (c ∘ e.symm ∘ Sum.inr)
  let f₁ := f.comp (productCoordinateInl A₁ A₂)
  let f₂ := f.comp (productCoordinateInr A₁ A₂)
  have hOp (Y : AlgebraicGroupLieAlgebra ℂ B₀) :
      (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) =
      F (((letI := τ.action; coactComponent (tangentFunctional _ (coordinateTangentMap f₁ Y)) v) ⊗ₜ[ℂ] w) +
        (v ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _ (coordinateTangentMap f₂ Y)) w))) := by
    rw [rationalLinearMap_tangent (transportedProductRationalTensor τ.action σ.action f)
      θ.action F hF Y (v ⊗ₜ[ℂ] w), transportedProductRationalTensor_tangent]
  have hne : F (v ⊗ₜ[ℂ] w) ≠ 0 := by
    intro he
    have he' := hFinj (he.trans F.map_zero.symm)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hw.1
    have he'' := congrArg (LinearMap.tensorComponent ψ) he'
    exact hv.1 (by simpa only [LinearMap.tensorComponent_tmul, hψ, one_smul, map_zero] using he'')
  apply originalAdaptedCartan_highest_of_native_matrix n μ hμ c hc hadapt C θ ξ (F (v ⊗ₜ[ℂ] w)) hne
  · intro Y γ hγ
    have h₁ : originalLeviNativeTangentMatrix (p + q) (c ∘ e.symm ∘ Sum.inl)
        (coordinateTangentMap f₁ Y) = Matrix.diagonal (fun i ↦ γ (e.symm (.inl i))) := by
      rw [hleft Y, hγ]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
    have h₂ : originalLeviNativeTangentMatrix r (c ∘ e.symm ∘ Sum.inr)
        (coordinateTangentMap f₂ Y) = Matrix.diagonal (fun i ↦ γ (e.symm (.inr i))) := by
      rw [hright Y, hγ]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
    have hsum : (∑ i, α i * γ (e.symm (.inl i))) +
        (∑ i, η i * γ (e.symm (.inr i))) =
        ∑ i, originalNativeCompactWeightCoordinates n ξ i * γ i := by
      rw [← e.symm.sum_comp (fun i ↦ originalNativeCompactWeightCoordinates n ξ i * γ i)]
      simp only [Fintype.sum_sum_type, hξleft, hξright]
    change (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) = _
    rw [hOp, hv.2.1 _ _ h₁, hw.2.1 _ _ h₂,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_smul, hsum]
  · intro Y hY
    have h₁ := hv.2.2 (coordinateTangentMap f₁ Y) (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · have h₂ := hw.2.2 (coordinateTangentMap f₂ Y) (fun i j hij ↦ ?_)
      · change (letI := θ.action; coactComponent (tangentFunctional B₀ Y) (F (v ⊗ₜ[ℂ] w))) = 0
        exact (hOp Y).trans (by
          simp only [h₁, h₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero])
      · rw [hright Y]
        exact hY _ _ (hrest hij)
    · rw [hleft Y]
      exact hY _ _ (hpos hij)
    · rw [hleft Y]
      exact hY _ _ (hneg hij)

/-- On the actual selected content fibres the axis ordering and both
factor tangent comparisons follow from the actual product defining
matrix comparison. No additional root-order or tangent comparison is
required. -/
theorem originalAdaptedCartan_contentLocal_product_highest (a : ℝ) (ha : 0 < a) :
    let e := contentLocalProductAxes c a ha
    ∀ (φ : B₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ]
      (compactLeviCoordinateAlgebra ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
        (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
       compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card (c ∘ e.symm ∘ Sum.inr)))),
    originalCompactProductMatrixComparison n c e φ →
    ∀ (τ : CompactType (compactLeviCoordinateAlgebra
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card) (c ∘ e.symm ∘ Sum.inl)))
      (σ : CompactType (compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ e.symm ∘ Sum.inr))) (θ : LeviCompactType B₀) (ξ : C.Weight)
      (α : Fin ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card) → ℂ)
      (η : Fin (contentLocalComplementSet c a).card → ℂ),
    (∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) = α i) →
    (∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr i)) = η i) →
    ∀ (v : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ),
    OriginalSignedBlockHighestVector (p := (contentLevelIndexSet c a).card)
      (q := (contentLevelIndexSet c (-a)).card) (c ∘ e.symm ∘ Sum.inl) τ.action α v →
    OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action η w →
    ∀ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
    Function.Injective F →
    (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
        θ.action.coact.comp F → C.IsLeviHighestWeight θ ξ := by
  intro e φ hφ τ σ θ ξ α η hα hη v w hv hw F hFinj hF
  apply originalAdaptedCartan_product_highest n μ hμ c hc hadapt C e φ.symm.toBialgHom
    ?_ ?_ ?_ ?_ ?_ τ σ θ ξ α η hα hη v w hv hw F hFinj hF
  · intro i j hij
    change (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl i))) ≤
      (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl j)))
    rw [contentLocalProductAxes_top, contentLocalProductAxes_top]
    exact (contentLevelIndex c a).monotone hij
  · intro i j hij
    change (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr j))) ≤
      (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr i)))
    rw [contentLocalProductAxes_bottom, contentLocalProductAxes_bottom]
    exact (contentLevelIndex c (-a)).monotone (Fin.rev_le_rev.mpr hij)
  · exact (contentLocalProductAxes_complement_mono c a ha).monotone
  · exact originalCompactProductLeftCoordinate_nativeTangent n c e φ hφ
  · exact originalCompactProductRightCoordinate_nativeTangent n c e φ hφ

/-- A highest compact type of the actual selected unitary factor and a
specified spectator highest vector give the exact highest weight of the
actual original compact Levi tensor type. The canonical product map,
Cartan comparison and positive compact root comparison are all used
here; none is an additional hypothesis. -/
theorem originalAdaptedCartan_contentLocal_unitary_highest (a : ℝ) (ha : 0 < a) :
    let e := contentLocalProductAxes c a ha
    let φ := contentLocalProductComplexHopfEquiv c a ha
    ∀ (τ : CompactType (compactLeviCoordinateAlgebra
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
        (c ∘ e.symm ∘ Sum.inl)))
      (σ : CompactType (compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ e.symm ∘ Sum.inr))) (θ : LeviCompactType B) (ξ : C.Weight)
      (ζ : UnitaryWeight (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
      (η : Fin (contentLocalComplementSet c a).card → ℂ),
    (contentLocalNativeUnitaryCompactCoordinates c a ha).HasHighestWeight τ ζ →
    (∀ i, originalNativeCompactWeightCoordinates n ξ (contentLevelIndex c a i) = (ζ.top i : ℂ)) →
    (∀ j, originalNativeCompactWeightCoordinates n ξ (contentNegativeLevelIndex c a j) = -(ζ.bottom j : ℂ)) →
    (∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr i)) = η i) →
    ∀ w : Fin σ.dim → ℂ,
    OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action η w →
    ∀ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
    Function.Injective F →
    (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
        θ.action.coact.comp F → C.IsLeviHighestWeight θ ξ := by
  intro e φ τ σ θ ξ ζ η hζ htop hbottom hη w hw F hFinj hF
  obtain ⟨v, hv⟩ := exists_originalSignedBlockHighestVector_of_grading
    (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
    (c ∘ e.symm ∘ Sum.inl) a ha (contentLocalProductAxes_factor_grading c a ha) τ ζ hζ
  apply originalAdaptedCartan_contentLocal_product_highest n μ hμ c hc hadapt C a ha
    φ (contentLocalProductComplexHopfEquiv_matrix c a ha) τ σ θ ξ
    (unitaryNativeWeightRow ζ) η ?_ hη v w hv hw F hFinj hF
  intro i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    change originalNativeCompactWeightCoordinates n ξ
      ((contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl j)))) = _
    rw [contentLocalProductAxes_top]
    simpa only [unitaryNativeWeightRow, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl] using htop j
  | inr j =>
    change originalNativeCompactWeightCoordinates n ξ
      ((contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr j)))) = _
    rw [contentLocalProductAxes_bottom]
    simpa only [unitaryNativeWeightRow, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr] using hbottom j

end ClassicalFPP.SectionFour
