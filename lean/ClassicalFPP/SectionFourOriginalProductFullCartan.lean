import ClassicalFPP.SectionFourOriginalFactorProductLie

/-! Actual full-Cartan squares for the original product Levi inclusion. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- Restriction of actual original full-Cartan coordinates to specified axes. -/
def originalFullCartanRestriction {n p : ℕ} (f : Fin p → Fin n) :
    originalNativeFullCartan n →ₗ[ℂ] originalNativeFullCartan p :=
  (originalNativeFullCartanCoordinates p).symm.toLinearMap.comp
    ((LinearMap.pi fun i ↦ LinearMap.proj (f i)).comp
      (originalNativeFullCartanCoordinates n).toLinearMap)

theorem originalFullCartanRestriction_parameter {n p : ℕ} (f : Fin p → Fin n) (v : Fin n → ℝ) :
    originalFullCartanRestriction f (originalNativeFullCartanParameter n v) =
      originalNativeFullCartanParameter p (v ∘ f) := by
  apply (originalNativeFullCartanCoordinates p).injective
  change (originalNativeFullCartanCoordinates p)
    ((originalNativeFullCartanCoordinates p).symm
      (fun i ↦ originalNativeFullCartanCoordinates n (originalNativeFullCartanParameter n v) (f i))) = _
  rw [(originalNativeFullCartanCoordinates p).apply_symm_apply,
    originalNativeFullCartanCoordinates_parameter, originalNativeFullCartanCoordinates_parameter]
  rfl

/-- Every complex full-Cartan element is the sum of its real and imaginary parameters. -/
theorem originalFullCartan_real_imag {n : ℕ} (H : originalNativeFullCartan n) :
    H = originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).re) +
      Complex.I • originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).im) := by
  apply (originalNativeFullCartanCoordinates n).injective
  rw [map_add, map_smul, originalNativeFullCartanCoordinates_parameter,
    originalNativeFullCartanCoordinates_parameter]
  ext i
  change originalNativeFullCartanCoordinates n H i =
    ((originalNativeFullCartanCoordinates n H i).re : ℂ) +
      Complex.I * ((originalNativeFullCartanCoordinates n H i).im : ℂ)
  simpa only [mul_comm] using (Complex.re_add_im (originalNativeFullCartanCoordinates n H i)).symm

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
local notation "j₁" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (c₁))
local notation "j₂" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi q (c₂))
local notation "r₁" => originalFullCartanRestriction (fun i : Fin p ↦ e.symm (.inl i))
local notation "r₂" => originalFullCartanRestriction (fun i : Fin q ↦ e.symm (.inr i))

/-- Joining the two original Cartan parameters gives the original full parameter. -/
theorem contentLeviProductLieJoin_parameter (v : Fin n → ℝ) :
    contentLeviProductLieJoin c e
      ((j₁) (originalNativeFullCartanParameter p (v ∘ e.symm ∘ Sum.inl)),
        (j₂) (originalNativeFullCartanParameter q (v ∘ e.symm ∘ Sum.inr))) =
      (j) (originalNativeFullCartanParameter n v) := by
  apply Subtype.ext
  apply (symplecticComplexification (I := Fin n)).injective
  apply Subtype.ext
  change contentLeviMatrix (contentLeviProductLieJoin c e _) = _
  rw [contentLeviProductLieJoin_matrix]
  change (compactLeviProductMatrixReindex e ℂ).symm
      (Matrix.fromBlocks
        (symplecticComplexification (originalNativeParameterElement p (v ∘ e.symm ∘ Sum.inl))).val 0 0
        (symplecticComplexification (originalNativeParameterElement q (v ∘ e.symm ∘ Sum.inr))).val) =
    (symplecticComplexification (originalNativeParameterElement n v)).val
  rw [originalNativeParameterElement_matrix, originalNativeParameterElement_matrix,
    originalNativeParameterElement_matrix]
  apply (compactLeviProductMatrixReindex e ℂ).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, compactLeviProductMatrixReindex_rotation]
  ext (i | i) (k | k) <;> simp

/-- The actual product inclusion commutes with both full-Cartan restrictions. -/
theorem contentLeviProductLieJoin_fullCartan (H : originalNativeFullCartan n) :
    contentLeviProductLieJoin c e ((j₁) ((r₁) H), (j₂) ((r₂) H)) = (j) H := by
  let F : originalNativeFullCartan n →ₗ[ℂ] originalRotationLeviLie n c :=
    (contentLeviProductLieJoin c e).toLinearMap.comp
      (((j₁).toLinearMap.comp (r₁)).prod ((j₂).toLinearMap.comp (r₂)))
  have hparam (v : Fin n → ℝ) : F (originalNativeFullCartanParameter n v) =
      (j) (originalNativeFullCartanParameter n v) := by
    change contentLeviProductLieJoin c e
      ((j₁) ((r₁) (originalNativeFullCartanParameter n v)),
        (j₂) ((r₂) (originalNativeFullCartanParameter n v))) = _
    rw [originalFullCartanRestriction_parameter, originalFullCartanRestriction_parameter]
    exact contentLeviProductLieJoin_parameter c e v
  change F H = (j) H
  calc
    F H = F (originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).re) +
      Complex.I • originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).im)) :=
      congrArg F (originalFullCartan_real_imag H)
    _ = (j) (originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).re) +
      Complex.I • originalNativeFullCartanParameter n
        (fun i ↦ (originalNativeFullCartanCoordinates n H i).im)) := by
      rw [map_add, map_smul, hparam, hparam, map_add, map_smul]
    _ = (j) H := congrArg (j) (originalFullCartan_real_imag H).symm

end ClassicalFPP.SectionFour
