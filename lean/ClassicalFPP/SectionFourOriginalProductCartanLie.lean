import ClassicalFPP.SectionFourOriginalProductFullCartan
import ClassicalFPP.SectionFourOriginalNativeFactorEntries

/-! The actual Cartan inclusion and projection squares for the original Levi product. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private theorem cartan_lie_zero {r : ℕ} (H T : originalNativeFullCartan r) : ⁅H, T⁆ = 0 :=
  Subtype.ext (originalNativeFullCartan_lie_eq_zero r H T)

/-- Restriction to specified original axes is an actual Cartan Lie homomorphism. -/
def originalFullCartanRestrictionLie {n p : ℕ} (f : Fin p → Fin n) :
    originalNativeFullCartan n →ₗ⁅ℂ⁆ originalNativeFullCartan p where
  toLinearMap := originalFullCartanRestriction f
  map_lie' {H T} := by
    change originalFullCartanRestriction f ⁅H, T⁆ =
      ⁅originalFullCartanRestriction f H, originalFullCartanRestriction f T⁆
    rw [cartan_lie_zero, map_zero, cartan_lie_zero]

@[simp] private theorem restriction_coordinates {n p : ℕ} (f : Fin p → Fin n)
    (H : originalNativeFullCartan n) (i : Fin p) :
    originalNativeFullCartanCoordinates p (originalFullCartanRestrictionLie f H) i =
      originalNativeFullCartanCoordinates n H (f i) := by
  change (originalNativeFullCartanCoordinates p)
    ((originalNativeFullCartanCoordinates p).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
local notation "j₁" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (c₁))
local notation "j₂" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi q (c₂))
local notation "r₁" => originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))
local notation "r₂" => originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))

private def cartanSplitLinear : originalNativeFullCartan n ≃ₗ[ℂ]
    (originalNativeFullCartan p × originalNativeFullCartan q) where
  toFun H := ((originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) H, (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) H)
  invFun K := (originalNativeFullCartanCoordinates n).symm
    (fun i ↦ Sum.elim (originalNativeFullCartanCoordinates p K.1)
      (originalNativeFullCartanCoordinates q K.2) (e i))
  left_inv H := by
    apply (originalNativeFullCartanCoordinates n).injective
    ext i
    simp only [LinearEquiv.apply_symm_apply]
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    cases i <;> simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
      restriction_coordinates]
  right_inv K := by
    apply Prod.ext
    · apply (originalNativeFullCartanCoordinates p).injective
      ext i
      simp only [restriction_coordinates, LinearEquiv.apply_symm_apply,
        Equiv.apply_symm_apply, Sum.elim_inl]
    · apply (originalNativeFullCartanCoordinates q).injective
      ext i
      simp only [restriction_coordinates, LinearEquiv.apply_symm_apply,
        Equiv.apply_symm_apply, Sum.elim_inr]
  map_add' H T := by simp only [map_add]; rfl
  map_smul' z H := by simp only [map_smul]; rfl

/-- The actual full Cartan splits into the two original full Cartans. -/
def originalFullCartanProductLieEquiv : originalNativeFullCartan n ≃ₗ⁅ℂ⁆
    (originalNativeFullCartan p × originalNativeFullCartan q) where
  __ := cartanSplitLinear e
  map_lie' {H T} := by
    change ((originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) ⁅H, T⁆, (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) ⁅H, T⁆) = (⁅(originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) H, (originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) T⁆, ⁅(originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) H, (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) T⁆)
    rw [LieHom.map_lie, LieHom.map_lie]

set_option backward.isDefEq.respectTransparency.types true

variable (habs : ∀ i k, |c₁ i| ≠ |c₂ k|)

/-- The original Levi projection restricts to the actual two Cartan restrictions. -/
theorem contentLeviProductLieEquiv_cartan
    {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
    (habs : ∀ (i : Fin p) (k : Fin q),
      |c (e.symm (.inl i))| ≠ |c (e.symm (.inr k))|)
    (H : originalNativeFullCartan n) :
    (contentLeviProductLieEquiv c e habs).symm
        ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H) =
      ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p
        (c ∘ e.symm ∘ Sum.inl)))
          (originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i)) H),
       (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi q
        (c ∘ e.symm ∘ Sum.inr)))
          (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i)) H)) := by
  apply (contentLeviProductLieEquiv c e habs).injective
  change (contentLeviProductLieEquiv c e habs)
    ((contentLeviProductLieEquiv c e habs).symm _) =
      (contentLeviProductLieEquiv c e habs) _
  rw [LieEquiv.apply_symm_apply]
  exact (contentLeviProductLieJoin_fullCartan c e H).symm

#check contentLeviProductLieEquiv_cartan

/-- Inclusion of the first full Cartan into the original full Cartan. -/
def originalProductFirstCartanInclusion :
    originalNativeFullCartan p →ₗ⁅ℂ⁆ originalNativeFullCartan n :=
  (originalFullCartanProductLieEquiv e).symm.toLieHom.comp
    (LieHom.inl ℂ (originalNativeFullCartan p) (originalNativeFullCartan q))

/-- The first-factor Cartan inclusion commutes with the actual original Levi inclusion. -/
theorem originalProductFirstCartanInclusion_square
    {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
    (habs : ∀ (i : Fin p) (k : Fin q),
      |c (e.symm (.inl i))| ≠ |c (e.symm (.inr k))|) :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)).comp (originalProductFirstCartanInclusion e) =
      (contentLeviProductLieEquiv c e habs).toLieHom.comp ((LieHom.inl ℂ _ _).comp (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (c ∘ e.symm ∘ Sum.inl)))) := by
  apply LieHom.ext
  intro H
  have h := contentLeviProductLieEquiv_cartan c e habs
    (originalProductFirstCartanInclusion e H)
  have hs : ((originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) (originalProductFirstCartanInclusion e H),
      (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) (originalProductFirstCartanInclusion e H)) = (H, 0) :=
    (originalFullCartanProductLieEquiv e).apply_symm_apply (H, 0)
  apply (contentLeviProductLieEquiv c e habs).symm.injective
  change (contentLeviProductLieEquiv c e habs).symm ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) (originalProductFirstCartanInclusion e H)) = (contentLeviProductLieEquiv c e habs).symm ((contentLeviProductLieEquiv c e habs) ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (c ∘ e.symm ∘ Sum.inl))) H, 0))
  rw [h, LieEquiv.symm_apply_apply]
  rw [show (originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) (originalProductFirstCartanInclusion e H) = H from congrArg Prod.fst hs,
    show (originalFullCartanRestrictionLie (fun i : Fin q ↦ e.symm (.inr i))) (originalProductFirstCartanInclusion e H) = 0 from congrArg Prod.snd hs, map_zero]

/-- The first-factor Cartan projection commutes with the actual original Levi projection. -/
theorem originalProductFirstCartanProjection_square
    {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
    (habs : ∀ (i : Fin p) (k : Fin q),
      |c (e.symm (.inl i))| ≠ |c (e.symm (.inr k))|) :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (c ∘ e.symm ∘ Sum.inl))).comp (originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))) =
      (LieHom.fst ℂ _ _).comp ((contentLeviProductLieEquiv c e habs).symm.toLieHom.comp (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))) := by
  apply LieHom.ext
  intro H
  exact (congrArg Prod.fst (contentLeviProductLieEquiv_cartan c e habs H)).symm

#check originalProductFirstCartanInclusion_square
#check originalProductFirstCartanProjection_square

end ClassicalFPP.SectionFour
