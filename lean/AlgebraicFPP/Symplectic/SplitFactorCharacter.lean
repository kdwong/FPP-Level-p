import AlgebraicFPP.Symplectic.SplitFactorPositive
import ClassicalFPP.SectionFourPositiveFactorCharacter
import ClassicalFPP.SectionFourTensorFactorCharacter
import ClassicalFPP.SectionFourZeroFactorRho

/-! The full character of the retained factor of the actual coarse Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
variable (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "S" => originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv c
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hc
variable (ν : Fin (contentLevelIndexSet (F ∘ signedContent μ) 0).card → ℤ) (hν : Antitone ν)
  (hs : ∀ i, site ν i = site μ (contentLevelIndex (F ∘ signedContent μ) 0 i))
local notation "C₀" => originalLowestPositiveCartan r ν hν
local notation "N₀" => positiveRootSubalgebra (C₀).h (C₀).positiveElement

theorem restored_projection (ψ : Module.Dual ℂ (originalNativeFullCartan n)) :
    zeroFactorFullParameter c (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance ψ (Q).rhoU) = zeroFactorFullParameter c ψ := by
  let u : Module.Dual ℂ (originalNativeFullCartan n) := (Q).rhoU
  change zeroFactorFullParameter c (ψ + u) = _
  apply (originalNativeFullWeightBasis _).repr.injective
  ext j
  simp only [zeroFactorFullParameter_coordinates, map_add, Finsupp.add_apply]
  rw [add_eq_left, originalNativeFullWeightBasis_repr_compact]
  exact originalAdaptedGrading_rhoU_zero_coordinate n μ hμ c hc
    (originalContentTransform_adapted n μ hμ F hm ho) _ (contentLevelIndex_level _ _ j)

include hν hs in
theorem positive_projection (x : (Q).leviPositiveRootSubalgebra) :
    ((E).symm x.val).1 ∈ N₀ := by
  let eL : (g₀ × S) ≃ₗ⁅ℂ⁆ (Q).l := E
  let f := eL.toLieHom.comp (LieHom.inl ℂ g₀ S)
  let pr := (LieHom.fst ℂ g₀ S).comp eL.symm.toLieHom
  let j := LieSubalgebra.inclusion (Q).cartan_le_levi
  have hp (H : (Q).C.h) (y : (Q).l) :
      (f.comp pr) ⁅j H, y⁆ = ⁅j H, (f.comp pr) y⁆ := by
    apply eL.symm.injective
    change eL.symm (eL ((eL.symm ⁅j H, y⁆).1, (0 : S))) =
      eL.symm ⁅j H, eL ((eL.symm y).1, (0 : S))⁆
    rw [LieEquiv.symm_apply_apply, LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.symm_apply_apply]
    change (⁅(eL.symm (j H)).1, (eL.symm y).1⁆, (0 : S)) =
      (⁅(eL.symm (j H)).1, (eL.symm y).1⁆, ⁅(eL.symm (j H)).2, (0 : S)⁆)
    rw [lie_zero]
  have h := leviPositiveRootSubalgebra_preserved_by_cartan_map Q (f.comp pr).toLinearMap hp x
  exact (positive_iff μ hμ c ν hν hs (pr x.val)).mp h

include hν hs in
/-- The full character of the actual retained symplectic tensor factor
is obtained by restricting the restored ambient parameter to its Cartan.
The tensor map must intertwine inclusion of this same retained factor. -/
theorem factor_character
    (Z : Representations (Q).leviPair) (ψ : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z ψ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : g₀ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : g₀) (v : V) (w : W), T (d x v ⊗ₜ[ℂ] w) =
      Z.action ((E) (x, 0)) (T (v ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) :
    HasInfinitesimalCharacter d ((C₀).centralCharacter (zeroFactorFullParameter c (@Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance ψ (Q).rhoU))) := by
  let f := (E).toLieHom.comp (LieHom.inl ℂ g₀ S)
  have hNi (x : N₀) : (E) (x.val, 0) ∈ (Q).leviPositiveRootSubalgebra :=
    (positive_iff μ hμ c ν hν hs x.val).mpr x.property
  have hρ := positiveFactor_rhoL Q C₀ (E) (zeroFactorCartanInclusion c)
    (zeroFactorCartanInclusion_square c) hNi (positive_projection μ hμ F hm ho hc ν hν hs)
  have hχ : HasInfinitesimalCharacter (Z.action.comp f)
      ((C₀).centralCharacter (zeroFactorFullParameter c ψ)) :=
    positiveFactor_hasInfinitesimalCharacter Q C₀ (E) (zeroFactorCartanInclusion c)
      (zeroFactorCartanInclusion_square c) hNi hρ Z ψ hZ
  have hrest := restored_projection μ hμ F hm ho hc ψ
  have hd := tensorFactor_hasInfinitesimalCharacter d (Z.action.comp f) T hT hLie w hw _ hχ
  simpa only [hrest] using hd

end Retained
end ClassicalFPP.SectionFour
