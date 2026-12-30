import ClassicalFPP.SectionTenFactorProjection
import ClassicalFPP.SectionTenProductParameters
import ClassicalFPP.SectionTenProductRho

/-! Restriction of the shifted infinitesimal character to the two centres. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


local notation "G" => positive E C D

theorem preserves_positive (B : PositiveCartan N) (f : L →ₗ⁅ℂ⁆ N)
    (W : Module.Dual ℂ C.h → Module.Dual ℂ B.h)
    (hW : ∀ φ, W φ B.positiveElement = φ C.positiveElement)
    (hf : ∀ φ : Module.Dual ℂ C.h, ∀ x ∈ rootSpace C.h φ, f x ∈ rootSpace B.h (W φ))
    (x : positiveRootSubalgebra C.h C.positiveElement) :
    f x.val ∈ positiveRootSubalgebra B.h B.positiveElement := by
  have hs : (positiveRootSubalgebra C.h C.positiveElement).toSubmodule ≤
      (positiveRootSubalgebra B.h B.positiveElement).toSubmodule.comap f.toLinearMap := by
    conv_lhs => simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    intro y hy
    have hm : 0 < ((W μ) B.positiveElement).re := by rw [hW]; exact hμ
    have incl : (rootSpace B.h (W μ)).toSubmodule ≤
        (positiveRootSubalgebra B.h B.positiveElement).toSubmodule := by
      simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le (W μ) (le_iSup_of_le hm le_rfl)
    exact incl (hf μ y hy)
  exact hs x.property

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem first_eval (μ : Module.Dual ℂ C.h) (ν : Module.Dual ℂ D.h) (x : C.h) :
    join E C D (μ,ν) ((split E C D).symm (x,0)) = μ x := by
  rw [join_apply,LieEquiv.apply_symm_apply,map_zero,add_zero]

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem second_eval (μ : Module.Dual ℂ C.h) (ν : Module.Dual ℂ D.h) (x : D.h) :
    join E C D (μ,ν) ((split E C D).symm (0,x)) = ν x := by
  rw [join_apply,LieEquiv.apply_symm_apply,map_zero,zero_add]

theorem first_character (Λ : (G).DominantRealParameter) :
    Λ.centralCharacter.comp (centerInclusion (firstInclusion E) (first_spans E)) =
      (firstParameter E C D Λ).centralCharacter := by
  refine character_comp C (G) (firstInclusion E) (first_spans E)
    (firstInclusion (split E C D)) ?_ ?_ _ _ ?_
  · intro x
    apply E.injective
    change E (E.symm (x.val,0)) =
      (((split E C D) ((split E C D).symm (x,0))).1.val,
       ((split E C D) ((split E C D).symm (x,0))).2.val)
    rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
    rfl
  · refine preserves_positive C (G) _ (fun μ ↦ join E C D (μ,0)) ?_
      (fun μ _ hx ↦ first_root_mem E C D μ hx)
    intro μ
    change join E C D (μ,0) (direction E C D) = _
    rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,add_zero]
  intro x
  change (Λ.val.val + (G).rho) ((split E C D).symm (x,0)) =
    ((firstWeight E C D Λ.val).val + C.rho) x
  rw [← join_weights E C D Λ.val,rho,LinearMap.add_apply]
  exact congrArg₂ (· + ·) (first_eval E C D (firstWeight E C D Λ.val).val
    (secondWeight E C D Λ.val).val x) (first_eval E C D C.rho D.rho x)

theorem second_character (Λ : (G).DominantRealParameter) :
    Λ.centralCharacter.comp (centerInclusion (secondInclusion E) (second_spans E)) =
      (secondParameter E C D Λ).centralCharacter := by
  refine character_comp D (G) (secondInclusion E) (second_spans E)
    (secondInclusion (split E C D)) ?_ ?_ _ _ ?_
  · intro x
    apply E.injective
    change E (E.symm (0,x.val)) =
      (((split E C D) ((split E C D).symm (0,x))).1.val,
       ((split E C D) ((split E C D).symm (0,x))).2.val)
    rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
    rfl
  · refine preserves_positive D (G) _ (fun μ ↦ join E C D (0,μ)) ?_
      (fun μ _ hx ↦ second_root_mem E C D μ hx)
    intro μ
    change join E C D (0,μ) (direction E C D) = _
    rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,zero_add]
  intro x
  change (Λ.val.val + (G).rho) ((split E C D).symm (0,x)) =
    ((secondWeight E C D Λ.val).val + D.rho) x
  rw [← join_weights E C D Λ.val,rho,LinearMap.add_apply]
  exact congrArg₂ (· + ·) (second_eval E C D (firstWeight E C D Λ.val).val
    (secondWeight E C D Λ.val).val x) (second_eval E C D C.rho D.rho x)

end ClassicalFPP.SectionTen.ProductSystem
