import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.SectionFourCentralSignActionTensor

/-! The evaluated moving tensor supplies the full detecting isotypic condition. -/

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {C K E g M U F : Type*} [Group C] [Group K]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup g] [Module ℝ g]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]

private local instance coinducedPartGroup
    (i : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind i σ)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- A nonzero evaluated action difference on a detecting tensor in a
compact invariant tangent summand yields condition (D4) in the full
complexified tangent space. -/
theorem smoothCompactDirection_detects_of_evaluatedDifference
    (iK : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind iK σ))
    (μ : Representation ℂ K U) (j : μ.IntertwiningMap S.toRepresentation)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g)) (ρ : Representation ℂ K M)
    (i : ρ.IntertwiningMap α) (τ : Representation ℂ K F)
    (Γ₀ Γ₁ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hCov : ∀ k X f, S.toRepresentation k ((Γ₁ - Γ₀) X f) =
      (Γ₁ - Γ₀) (α k X) (S.toRepresentation k f))
    (ℓ : Module.Dual ℂ E) (x : isotypic τ (ρ.tprod μ)) :
    let ev : S.toSubmodule →ₗ[ℂ] E :=
      { toFun := fun v ↦ v.val.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (ordinaryEvaluatedLieAction i.toLinearMap ev Γ₁ ℓ j.toLinearMap -
      ordinaryEvaluatedLieAction i.toLinearMap ev Γ₀ ℓ j.toLinearMap) x.val ≠ 0 →
    ∃ y : isotypic τ (α.tprod μ),
      (SectionThree.compactDirectionTensorMap iK σ S μ j α (Γ₁ - Γ₀) hCov y).val.val 1 ≠ 0 := by
  intro ev hx
  let I := i.rTensor μ
  let T := SectionThree.compactDirectionTensorMap iK σ S μ j α (Γ₁ - Γ₀) hCov
  have hI : I x.val ∈ isotypic τ (α.tprod μ) :=
    isotypic_map_mem_of_intertwiner τ (ρ.tprod μ) (α.tprod μ) I x.property
  have h : (ℓ.comp ev).comp (T.toLinearMap.comp I.toLinearMap) =
      ordinaryEvaluatedLieAction i.toLinearMap ev Γ₁ ℓ j.toLinearMap -
        ordinaryEvaluatedLieAction i.toLinearMap ev Γ₀ ℓ j.toLinearMap := by
    apply TensorProduct.ext'
    intro Y u
    change ℓ (ev ((Γ₁ - Γ₀) (i Y) (j u))) =
      ℓ (ev (Γ₁ (i Y) (j u))) - ℓ (ev (Γ₀ (i Y) (j u)))
    simp only [LinearMap.sub_apply, map_sub]
  refine ⟨⟨I x.val, hI⟩, fun hz ↦ hx ?_⟩
  rw [← h]
  change ℓ (ev (T (I x.val))) = 0
  change ev (T (I x.val)) = 0 at hz
  rw [hz, map_zero]

end ClassicalFPP.SectionFour
