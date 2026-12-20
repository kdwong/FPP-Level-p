import ClassicalFPP.SectionFourOriginalNativePositiveMatrix
import ClassicalFPP.SectionFourMatrixHeightOrder
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection

/-! The actual original Levi yields the standard lower matrix Cartan projection. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private def productLieEquiv {L₁ L₂ S₁ S₂ : Type*}
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    [LieRing S₁] [LieAlgebra ℂ S₁] [LieRing S₂] [LieAlgebra ℂ S₂]
    (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (f : S₁ ≃ₗ⁅ℂ⁆ S₂) : (L₁ × S₁) ≃ₗ⁅ℂ⁆ (L₂ × S₂) where
  __ := e.toLinearEquiv.prodCongr f.toLinearEquiv
  map_lie' {x y} := Prod.ext (e.map_lie x.1 y.1) (f.map_lie x.2 y.2)

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "axes" => contentLocalProductAxes c a ha
local notation "c₂" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inr

/-- The increasing order of the actual distinct native heights. -/
def contentLocalNativeHeightOrder : Equiv.Perm (Fin m) :=
  Classical.choose (exists_heightOrderPermutation (contentLocalNativePositiveHeight c a ha μ)
    (contentLocalNativePositiveHeight_injective c a ha μ hμ))

theorem contentLocalNativeHeightOrder_strictMono :
    StrictMono (contentLocalNativePositiveHeight c a ha μ ∘ contentLocalNativeHeightOrder c a ha μ hμ) :=
  Classical.choose_spec (exists_heightOrderPermutation (contentLocalNativePositiveHeight c a ha μ)
    (contentLocalNativePositiveHeight_injective c a ha μ hμ))

/-- The actual product equivalence in increasing native matrix order. -/
def contentLocalNativeOrderedProductLieEquiv :
    (Matrix (Fin m) (Fin m) ℂ × originalRotationLeviLie r (c₂)) ≃ₗ⁅ℂ⁆
      originalRotationLeviLie n c :=
  (productLieEquiv
    ((Matrix.reindexLieEquiv (contentLocalNativeHeightOrder c a ha μ hμ)).trans
      (contentLocalNativeFactorLieEquiv c a ha).symm)
    (LieEquiv.refl : originalRotationLeviLie r (c₂) ≃ₗ⁅ℂ⁆
      originalRotationLeviLie r (c₂))).trans
      (contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha))

/-- The actual defining matrix projection in increasing height order. -/
def contentLocalNativeOrderedProjection : originalRotationLeviLie n c →ₗ⁅ℂ⁆
    Matrix (Fin m) (Fin m) ℂ :=
  (LieHom.fst ℂ _ _).comp (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ).symm.toLieHom

theorem contentLocalNativeOrderedProjection_eq (x : originalRotationLeviLie n c) :
    contentLocalNativeOrderedProjection c a ha μ hμ x =
      Matrix.reindexLieEquiv (contentLocalNativeHeightOrder c a ha μ hμ).symm
        (contentLocalNativeFactorProjection c a ha x) := rfl

/-- Restriction of the ordered defining projection to the full original Cartan. -/
def contentLocalNativeOrderedCartan : originalNativeFullCartan n →ₗ⁅ℂ⁆ matrixDiagonalLie m where
  toFun H := ⟨contentLocalNativeOrderedProjection c a ha μ hμ
    ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H), by
      intro i j hij
      rw [contentLocalNativeOrderedProjection_eq]
      change contentLocalNativeFactorProjection c a ha
        ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H)
          (contentLocalNativeHeightOrder c a ha μ hμ i)
          (contentLocalNativeHeightOrder c a ha μ hμ j) = 0
      rw [contentLocalNativeFactorProjection_fullCartan]
      exact Matrix.diagonal_apply_ne _
        (fun he ↦ hij ((contentLocalNativeHeightOrder c a ha μ hμ).injective he))⟩
  map_add' H T := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' z H := Subtype.ext (by simp only [map_smul, RingHom.id_apply]; rfl)
  map_lie' {H T} := Subtype.ext (by simp only [LieHom.map_lie]; rfl)

variable (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt

/-- The actual ordered projection sends the original positive Levi into
the standard strictly lower triangular matrix algebra. -/
theorem contentLocalNativeOrderedProjection_positive (x : (Q).leviPositiveRootSubalgebra) :
    contentLocalNativeOrderedProjection c a ha μ hμ x.val ∈ matrixLowerStrictLie m := by
  change contentLocalNativeOrderedProjection c a ha μ hμ
    (⟨x.val.val, x.val.property⟩ : originalRotationLeviLie n c) ∈ matrixLowerStrictLie m
  rw [contentLocalNativeOrderedProjection_eq]
  exact matrixHeightPositive_reindex_lower _ _
    (contentLocalNativeHeightOrder_strictMono c a ha μ hμ) _
    (originalNative_positive_projection_matrixHeight c a ha μ hμ hc hadapt x)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The defining Cartan projection of the actual original Levi gives
the standard lower matrix Cartan projection, with its full center retained. -/
theorem originalNativeOrderedCartanProjection_isMatrixLower
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (Q).C.h)
    (hπ : ∀ z, z.val - Umap (LieSubalgebra.inclusion (Q).cartan_le_levi) (π z) ∈
      Submodule.span ℂ {u : U (Q).l | ∃ (x : (Q).leviPositiveRootSubalgebra) (v : U (Q).l),
        u = ι ℂ (x : (Q).l) * v}) :
    IsMatrixLowerCartanProjection m
      (parabolicProductFactorCartanProjection (Q)
        (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
        (contentLocalNativeOrderedCartan c a ha μ hμ) π) := by
  exact parabolicProductFactorCartanProjection_congruence (Q)
    (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
    (matrixLowerStrictLie m) (contentLocalNativeOrderedCartan c a ha μ hμ) rfl
    (contentLocalNativeOrderedProjection_positive c a ha μ hμ hc hadapt) π hπ

end ClassicalFPP.SectionFour
