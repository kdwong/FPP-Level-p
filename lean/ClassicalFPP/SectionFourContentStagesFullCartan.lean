import ClassicalFPP.SectionFourRelativeFullRho
import ClassicalFPP.SectionFourContentStagesRadicalSplit
import ClassicalFPP.SectionFourContentStagesRadical
import ClassicalFPP.SectionFourNestedCompactDegree
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
import ClassicalFPP.ParabolicRhoTrace

/-! The actual relative nilradical half-trace for a content coarsening. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

private theorem trace_sum_of_equiv {U W V : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V] (E : (U × W) ≃ₗ[ℂ] V)
    (a : Module.End ℂ V) (aU : Module.End ℂ U) (aW : Module.End ℂ W)
    (he : ∀ u v, a (E (u, v)) = E (aU u, aW v)) :
    LinearMap.trace ℂ V a = LinearMap.trace ℂ U aU + LinearMap.trace ℂ W aW := by
  have hc : E.symm.conj a = LinearMap.prodMap aU aW := by
    apply LinearMap.ext
    intro x
    change E.symm (a (E (x.1, x.2))) = _
    exact (congrArg E.symm (he x.1 x.2)).trans (E.symm_apply_apply _)
  have ht := LinearMap.trace_conj' a E.symm
  rw [hc, LinearMap.trace_prodMap'] at ht
  exact ht.symm

private theorem half_difference (a b c A B : ℂ) (ht : a = b + c)
    (ha : (1 / 2 : ℂ) * a = A) (hb : (1 / 2 : ℂ) * b = B) :
    (1 / 2 : ℂ) * c = A - B := by
  rw [← ha, ← hb, ht]
  ring

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The actual fine full Cartan section into the relative parabolic. -/
def contentStagesFullCartanSection (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hodd : ∀ x, F (-x) = -F x) :
    originalNativeFullCartan n →ₗ⁅ℂ⁆ contentStagesParabolicLie n c F :=
  (contentStagesLeviSection n c F hodd).comp
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))

theorem contentStagesFullCartanSection_eq (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hodd : ∀ x, F (-x) = -F x) :
    contentStagesFullCartanSection n c F hodd =
      (contentStagesLeviSection n c F hodd).comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) := rfl

theorem contentStagesFullCartanSection_apply (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hodd : ∀ x, F (-x) = -F x) (H : originalNativeFullCartan n) :
    ((contentStagesFullCartanSection n c F hodd H : originalGradedLevi n (F ∘ c)) : g) =
      (H : g) := rfl

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "R" => (N).relative
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs

/-- The actual relative adjoint action along the full original Cartan
preserves the two summands of the vector-space nilradical decomposition. -/
theorem contentStagesRadicalSplit_full_action (H : originalNativeFullCartan n)
    (u : (Q₂).u) (v : (R).radical.V) :
    (Q₁).radicalAction (LieSubalgebra.inclusion
        ((Q₁).cartan_le_levi.trans (Q₁).levi_le_parabolic) H)
      (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v)) =
    contentStagesRadicalSplit n μ hμ hc F hmono hodd hs
      ((Q₂).radicalAction (LieSubalgebra.inclusion
          ((Q₂).cartan_le_levi.trans (Q₂).levi_le_parabolic) H) u,
        (R).radical.action (contentStagesFullCartanSection n c F hodd H) v) := by
  have hr := congrArg (fun x : (Q₂).l ↦ (x : g))
    ((R).radical_action (contentStagesFullCartanSection n c F hodd H) v)
  change ((R).radicalEmbedding ((R).radical.action
      (contentStagesFullCartanSection n c F hodd H) v) : g) =
    ⁅(H : g), ((R).radicalEmbedding v : g)⁆ at hr
  have ho := (Q₂).radical_lie (LieSubalgebra.inclusion
    ((Q₂).cartan_le_levi.trans (Q₂).levi_le_parabolic) H) u
  change ((Q₂).radicalAction _ u : g) = ⁅(H : g), (u : g)⁆ at ho
  apply Subtype.ext
  change ((Q₁).radicalAction _ (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v)) : g) =
    ((Q₂).radicalAction _ u : g) + ((R).radicalEmbedding ((R).radical.action
      (contentStagesFullCartanSection n c F hodd H) v) : g)
  calc
    _ = ⁅(H : g), (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v) : g)⁆ :=
      (Q₁).radical_lie (LieSubalgebra.inclusion
        ((Q₁).cartan_le_levi.trans (Q₁).levi_le_parabolic) H)
        (contentStagesRadicalSplit n μ hμ hc F hmono hodd hs (u, v))
    _ = ⁅(H : g), (u : g) + ((R).radicalEmbedding v : g)⁆ :=
      congrArg (fun z : g ↦ ⁅(H : g), z⁆)
        (contentStagesRadicalSplit_apply n μ hμ hc F hmono hodd hs u v)
    _ = ⁅(H : g), (u : g)⁆ + ⁅(H : g), ((R).radicalEmbedding v : g)⁆ := LieRing.lie_add _ _ _
    _ = _ := congrArg₂ (fun z w : g ↦ z + w) ho.symm hr.symm

/-- Half the actual relative adjoint trace on the full original Cartan. -/
def contentStagesRelativeFullRho (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0) :
    Module.Dual ℂ (originalNativeFullCartan n) :=
  relativeFullCartanRho (contentTransformNestedData n μ hμ hc F hmono hodd hs).relative
    (contentStagesFullCartanSection n (signedContent μ) F hodd)

theorem contentStagesRelativeFullRho_apply (H : originalNativeFullCartan n) :
    contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs H =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (R).radical.V
        ((R).radical.action (contentStagesFullCartanSection n c F hodd H)) :=
  relativeFullCartanRho_apply (R) (contentStagesFullCartanSection n c F hodd) H

/-- The relative full-Cartan half-trace is exactly the difference of
the fine and outer nilradical half-sums. -/
theorem contentStages_relativeFullRho :
    contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs =
      (show Module.Dual ℂ (originalNativeFullCartan n) from (Q₁).rhoU) -
        (show Module.Dual ℂ (originalNativeFullCartan n) from (Q₂).rhoU) := by
  letI := (R).radical_finite
  let E := contentStagesRadicalSplit n μ hμ hc F hmono hodd hs
  apply LinearMap.ext
  intro H
  let a₁ : Module.End ℂ (Q₁).u := (Q₁).radicalAction
    (LieSubalgebra.inclusion ((Q₁).cartan_le_levi.trans (Q₁).levi_le_parabolic) H)
  let a₂ : Module.End ℂ (Q₂).u := (Q₂).radicalAction
    (LieSubalgebra.inclusion ((Q₂).cartan_le_levi.trans (Q₂).levi_le_parabolic) H)
  let aR : Module.End ℂ (R).radical.V := (R).radical.action
    (contentStagesFullCartanSection n c F hodd H)
  have he (u v) : a₁ (E (u, v)) = E (a₂ u, aR v) :=
    contentStagesRadicalSplit_full_action n μ hμ hc F hmono hodd hs H u v
  have ht := trace_sum_of_equiv (U := (Q₂).u) (W := (R).radical.V) (V := (Q₁).u) E a₁ a₂ aR he
  have hf := (Q₁).leviRhoUCharacter_restrict H
  have ho := (Q₂).leviRhoUCharacter_restrict H
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Q₁).u a₁ = (Q₁).rhoU H at hf
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Q₂).u a₂ = (Q₂).rhoU H at ho
  have hscalar : (1 / 2 : ℂ) * LinearMap.trace ℂ (R).radical.V aR =
      (Q₁).rhoU H - (Q₂).rhoU H :=
    half_difference _ _ _ _ _ ht hf ho
  exact (contentStagesRelativeFullRho_apply n μ hμ hc F hmono hodd hs H).trans hscalar

/-- The genuine relative determinant restricts to twice the relative
full-Cartan half-sum, with its central coordinates retained. -/
theorem contentStages_relativeDeterminant_fullCartan :
    (R).determinant.differential.toLinearMap.comp
        (contentStagesFullCartanSection n c F hodd).toLinearMap =
      2 • contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs :=
  relativeDeterminant_fullCartan (R) (contentStagesFullCartanSection n c F hodd)

end ClassicalFPP.SectionFour
