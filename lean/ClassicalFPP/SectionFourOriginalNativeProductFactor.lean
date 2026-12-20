import ClassicalFPP.SectionFourOriginalProductPositiveRoots
import ClassicalFPP.SectionFourOriginalNativeFactorCartan
import ClassicalFPP.SectionFourContentLevelProductAxes

/-! The actual native matrix projection and section of an original signed-level factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- The native defining Lie equivalence for a literally equal signed grading. -/
def originalGradingNativeLieEquiv (p q : ℕ) (t : Fin (p + q) → ℝ)
    (a : ℝ) (ha : 0 < a) (ht : t = compactFactorSignedLevel p q a) :
    originalRotationLeviLie (p + q) t ≃ₗ⁅ℂ⁆ Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  ht.symm ▸ originalNativePositiveLieEquiv p q a ha

theorem originalGradingNativeLieEquiv_fullCartan (p q : ℕ) (t : Fin (p + q) → ℝ)
    (a : ℝ) (ha : 0 < a) (ht : t = compactFactorSignedLevel p q a)
    (H : originalNativeFullCartan (p + q)) :
    originalGradingNativeLieEquiv p q t a ha ht
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi (p + q) t)) H) =
      Matrix.diagonal (fun i ↦ ((compactFactorSigns p q i : ℝ) : ℂ) *
        originalNativeFullCartanCoordinates (p + q) H i) := by
  subst t
  exact originalNativePositiveLieEquiv_fullCartan p q a ha H

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "c₂" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inr

/-- The native Lie equivalence on the actual selected factor, in its prescribed row order. -/
def contentLocalNativeFactorLieEquiv : originalRotationLeviLie m (c₁) ≃ₗ⁅ℂ⁆
    Matrix (Fin m) (Fin m) ℂ :=
  originalGradingNativeLieEquiv p q (c₁) a ha (contentLocalProductAxes_factor_grading c a ha)

/-- The actual original Levi projection to the defining general linear factor. -/
def contentLocalNativeFactorProjection : originalRotationLeviLie n c →ₗ⁅ℂ⁆
    Matrix (Fin m) (Fin m) ℂ :=
  (contentLocalNativeFactorLieEquiv c a ha).toLieHom.comp
    ((LieHom.fst ℂ _ _).comp
      (contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha)).symm.toLieHom)

/-- The actual inclusion of the defining general linear factor into the original Levi. -/
def contentLocalNativeFactorSection : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆
    originalRotationLeviLie n c :=
  (contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha)).toLieHom.comp
    ((LieHom.inl ℂ _ _).comp (contentLocalNativeFactorLieEquiv c a ha).symm.toLieHom)

theorem contentLocalNativeFactorProjection_section (A : Matrix (Fin m) (Fin m) ℂ) :
    contentLocalNativeFactorProjection c a ha (contentLocalNativeFactorSection c a ha A) = A := by
  change (contentLocalNativeFactorLieEquiv c a ha)
    (((contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha)).symm
      ((contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha))
        ((contentLocalNativeFactorLieEquiv c a ha).symm A, 0))).1) = A
  rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]

theorem contentLocalNativeFactorProjection_fullCartan (H : originalNativeFullCartan n) :
    contentLocalNativeFactorProjection c a ha
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H) =
      Matrix.diagonal (fun i ↦ ((compactFactorSigns p q i : ℝ) : ℂ) *
        originalNativeFullCartanCoordinates n H ((axes).symm (.inl i))) := by
  change (contentLocalNativeFactorLieEquiv c a ha)
    (((contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha)).symm
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H)).1) = _
  rw [contentLeviProductLieEquiv_cartan]
  change originalGradingNativeLieEquiv p q (c₁) a ha
    (contentLocalProductAxes_factor_grading c a ha)
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m (c₁)))
        (originalFullCartanRestrictionLie (fun i : Fin m ↦ (axes).symm (.inl i)) H)) = _
  rw [originalGradingNativeLieEquiv_fullCartan]
  congr 1
  funext i
  congr 1
  change (originalNativeFullCartanCoordinates m)
    ((originalNativeFullCartanCoordinates m).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The matrix projection intertwines the actual original Cartan action. -/
theorem contentLocalNativeFactorProjection_cartan_lie
    (H : originalNativeFullCartan n) (x : originalRotationLeviLie n c) :
    contentLocalNativeFactorProjection c a ha
      ⁅(LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H, x⁆ =
      ⁅Matrix.diagonal (fun i ↦ ((compactFactorSigns p q i : ℝ) : ℂ) *
        originalNativeFullCartanCoordinates n H ((axes).symm (.inl i))),
        contentLocalNativeFactorProjection c a ha x⁆ := by
  rw [LieHom.map_lie, contentLocalNativeFactorProjection_fullCartan]

end ClassicalFPP.SectionFour
