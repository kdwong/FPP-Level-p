import ClassicalFPP.SectionFourZeroFactorCartan
import ClassicalFPP.SectionFourOriginalPositiveCartanMap
import ClassicalFPP.SectionFourZeroFibreSignedOrder
import ClassicalFPP.SectionFourOriginalProductPositiveRoots

/-! The genuine prescribed positive system on the residual zero-content symplectic factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet (c) 0).card
local notation "p" => (nonzeroContentIndexSet (c)).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "e" => zeroFirstProductAxes (c)
local notation "S" => originalGradedLevi p ((c) ∘ (e).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv (c)
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n (c))
local notation "f" => (originalGradedLevi n (c)).incl.comp ((E).toLieHom.comp (LieHom.inl ℂ g₀ S))
local notation "pr" => (LieHom.fst ℂ g₀ S).comp (E).symm.toLieHom
local notation "ν" => zeroContentFibreWeight μ
local notation "N₀" => originalGradedRadical r (originalLowestPositiveVector (ν))

theorem zeroFactorCartan_bracket (H : originalNativeFullCartan n) (x : g₀) :
    ⁅H.val, (f) x⁆ = (f) ⁅(zeroFactorCartanRestriction (c) H).val, x⁆ := by
  have he : ⁅(j) H, (E) (x, 0)⁆ = (E) (⁅(zeroFactorCartanRestriction (c) H).val, x⁆, 0) := by
    apply (E).symm.injective
    change (E).symm ⁅(j) H, (E) (x, 0)⁆ =
      (E).symm ((E) (⁅(zeroFactorCartanRestriction (c) H).val, x⁆, 0))
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    have hp := DFunLike.congr_fun (zeroFactorCartanRestriction_square (c)) H
    change (zeroFactorCartanRestriction (c) H).val = ((E).symm ((j) H)).1 at hp
    change (⁅((E).symm ((j) H)).1, x⁆, ⁅((E).symm ((j) H)).2, (0 : S)⁆) = _
    rw [← hp, lie_zero]
  exact congrArg (fun X : originalGradedLevi n (c) ↦ X.val) he

include hμ in
private theorem zeroFactor_root_sign (α : (originalNativeFullCartan r).root) :
    0 < (α.1 (originalNativeFullCartanParameter r (originalLowestPositiveVector (ν)))).re ↔
      0 < (α.1 (zeroFactorCartanRestriction (c)
        (originalNativeFullCartanParameter n (originalLowestPositiveVector μ)))).re := by
  obtain ⟨a, b, _, he⟩ := originalNativeFull_root_coordinates r α
  have hp : zeroFactorCartanRestriction (c)
      (originalNativeFullCartanParameter n (originalLowestPositiveVector μ)) =
    originalNativeFullCartanParameter r (originalLowestPositiveVector μ ∘ contentLevelIndex (c) 0) :=
    originalFullCartanRestriction_parameter _ _
  rw [hp, he, he, originalNativeFullCartanCoordinates_parameter,
    originalNativeFullCartanCoordinates_parameter]
  have hr {m : ℕ} (v : Fin m → ℝ) (a : Fin m ⊕ Fin m) :
      (nativeSignedDiagonal (fun i ↦ (v i : ℂ)) a).re = signedRealDiagonal v a := by
    cases a <;> rfl
  have hc (a : Fin r ⊕ Fin r) :
      signedRealDiagonal (originalLowestPositiveVector μ ∘ contentLevelIndex (c) 0) a =
        signedRealDiagonal (originalLowestPositiveVector μ)
          (Sum.map (contentLevelIndex (c) 0) (contentLevelIndex (c) 0) a) := by
    cases a <;> rfl
  simpa only [Complex.sub_re, hr, hc, sub_pos] using
    zeroContentFibreWeight_signed_order_iff μ hμ b a

include hμ in
/-- The positive subalgebra induced from the original ambient pair is
exactly the prescribed positive subalgebra of the actual zero factor. -/
theorem zeroFactor_positive_iff (x : g₀) :
    (f) x ∈ originalGradedRadical n (originalLowestPositiveVector μ) ↔ x ∈ (N₀) := by
  apply originalPositiveCartanMap_mem_iff (originalLowestPositiveVector (ν))
    (originalLowestPositiveVector μ) (f) ?_ (zeroFactorCartanInclusion (c))
    (zeroFactorCartanRestriction (c)) ?_ (zeroFactorCartan_bracket μ) (zeroFactor_root_sign μ hμ) x
  · intro x y h
    have he : (E) (x, 0) = (E) (y, 0) := Subtype.ext h
    exact congrArg Prod.fst ((E).injective he)
  · intro H
    exact (congrArg (fun X : originalGradedLevi n (c) ↦ X.val)
      (DFunLike.congr_fun (zeroFactorCartanInclusion_square (c)) H)).symm

variable (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc

theorem zeroFactor_positive_inclusion (x : N₀) : (E) (x.val, 0) ∈ (Q).leviPositiveRootSubalgebra :=
  (zeroFactor_positive_iff μ hμ x.val).mpr x.property

theorem zeroFactor_positive_projection (x : (Q).leviPositiveRootSubalgebra) : (pr) x.val ∈ (N₀) := by
  have hp : (E) ((pr) x.val, 0) ∈ (Q).leviPositiveRootSubalgebra := by
    apply leviPositiveRootSubalgebra_preserved_by_cartan_map (Q)
      (((E).toLinearMap.comp (LinearMap.inl ℂ g₀ S)).comp (pr).toLinearMap) ?_ x
    intro H y
    apply (E).symm.injective
    change (E).symm ((E) (((E).symm ⁅(j) H, y⁆).1, 0)) =
      (E).symm ⁅(j) H, (E) (((E).symm y).1, 0)⁆
    rw [LieEquiv.symm_apply_apply, LieEquiv.map_lie, LieEquiv.map_lie,
      LieEquiv.symm_apply_apply]
    change (⁅_, _⁆, 0) = (⁅_, _⁆, ⁅_, (0 : S)⁆)
    rw [lie_zero]
  exact (zeroFactor_positive_iff μ hμ ((pr) x.val)).mp hp

end ClassicalFPP.SectionFour
