import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourPositiveFactorCharacter
import ClassicalFPP.SectionFourTensorFactorCharacter
import ClassicalFPP.SectionFourZeroFactorRho

/-! The full character of the central factor of the actual coarse Levi. -/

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

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
variable (hc : centralContentValue ∘ signedContent μ ≠ 0)
local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "S" => originalGradedLevi k (c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inr)
local notation "E" => zeroFactorProductLieEquiv c
local notation "Q" => centralContentParabolic n μ hμ hc
local notation "C₀" => originalLowestPositiveCartan r (centralContentFactorWeight μ)
  (centralContentFactorWeight_antitone μ hμ)
local notation "N₀" => positiveRootSubalgebra (C₀).h (C₀).positiveElement

include hc in
private theorem centralContentFactor_positive_projection (x : (Q).leviPositiveRootSubalgebra) :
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
  exact (centralContentFactor_positive_iff μ hμ (pr x.val)).mp h

include hc in
/-- The full character of the actual central symplectic tensor factor
is obtained by restricting the restored ambient parameter to its Cartan.
The tensor map must intertwine inclusion of this same central factor. -/
theorem centralContentFactor_hasInfinitesimalCharacter
    (Z : PairModule (Q).leviPair) (ψ : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z ψ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : g₀ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : g₀) (v : V) (w : W), T (d x v ⊗ₜ[ℂ] w) =
      Z.action ((E) (x, 0)) (T (v ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) :
    HasInfinitesimalCharacter d ((C₀).centralCharacter (zeroFactorFullParameter c (ψ + (Q).rhoU))) := by
  let f := (E).toLieHom.comp (LieHom.inl ℂ g₀ S)
  have hNi (x : N₀) : (E) (x.val, 0) ∈ (Q).leviPositiveRootSubalgebra :=
    (centralContentFactor_positive_iff μ hμ x.val).mpr x.property
  have hρ := positiveFactor_rhoL Q C₀ (E) (zeroFactorCartanInclusion c)
    (zeroFactorCartanInclusion_square c) hNi (centralContentFactor_positive_projection μ hμ hc)
  have hχ : HasInfinitesimalCharacter (Z.action.comp f)
      ((C₀).centralCharacter (zeroFactorFullParameter c ψ)) :=
    positiveFactor_hasInfinitesimalCharacter Q C₀ (E) (zeroFactorCartanInclusion c)
      (zeroFactorCartanInclusion_square c) hNi hρ Z ψ hZ
  have hrest : zeroFactorFullParameter c (ψ + (Q).rhoU) = zeroFactorFullParameter c ψ :=
    centralContentFactorParameter_restored μ hμ hc ψ
  have hd := tensorFactor_hasInfinitesimalCharacter d (Z.action.comp f) T hT hLie w hw _ hχ
  simpa only [hrest] using hd

end ClassicalFPP.SectionFour
