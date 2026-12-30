import ClassicalFPP.SectionTenProjectionAction
import ClassicalFPP.SectionTenProductCharacter
import ClassicalFPP.SectionTenSplitSubalgebra

/-! Opposite Harish-Chandra projection for the Levi of a product parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


attribute [local instance 100] LieRing.ofAssociativeRing

variable (l : LieSubalgebra ℂ L) (s : LieSubalgebra ℂ N)
  (hl : C.h ≤ l) (hs : (positive E C D).h ≤ s)
  (he : ∀ x, x ∈ s ↔ (E x).1 ∈ l)
local notation "G" => positive E C D
local notation "R" => fullSecond E s l he
local notation "F" => split E C D
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The positive root subalgebra of a Levi containing the chosen Cartan. -/
abbrev leviPositive := (positiveRootSubalgebra C.h C.positiveElement).comap l.incl

/-- The product projection satisfies the defining congruence in the Levi,
including its centre when the derived algebra is proper. -/
theorem levi_projection (p : Z (U l) →ₐ[ℂ] U C.h)
    (hp : ∀ z : Z (U l), z.val - inc (LieSubalgebra.inclusion hl) (p z) ∈
      positiveTerms (leviPositive C l)) (z : Z (U s)) :
    z.val - inc (LieSubalgebra.inclusion hs) (projectionFactors (R) (F) p D.oppositeProjection z) ∈
      positiveTerms (leviPositive (G) s) := by
  refine projectionFactors_congruence (R) (F) p D.oppositeProjection
    (leviPositive C l) (positiveRootSubalgebra D.h D.positiveElement)
    (leviPositive (G) s) (LieSubalgebra.inclusion hl) D.h.incl (LieSubalgebra.inclusion hs)
    ?_ ?_ ?_ ?_ hp ?_ z
  · intro x
    change firstInclusion E x.val.val ∈ positiveRootSubalgebra (G).h (G).positiveElement
    refine preserves_positive C (G) _ (fun μ ↦ join E C D (μ,0)) ?_
      (fun μ _ hx ↦ first_root_mem E C D μ hx) ⟨x.val.val,x.property⟩
    intro μ
    change join E C D (μ,0) (direction E C D) = _
    rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,add_zero]
  · intro x
    change secondInclusion E x.val ∈ positiveRootSubalgebra (G).h (G).positiveElement
    refine preserves_positive D (G) _ (fun μ ↦ join E C D (0,μ)) ?_
      (fun μ _ hx ↦ second_root_mem E C D μ hx) x
    intro μ
    change join E C D (0,μ) (direction E C D) = _
    rw [join_apply,direction,LieEquiv.apply_symm_apply,LinearMap.zero_apply,zero_add]
  · intro x
    apply Subtype.ext
    apply E.injective
    change E (E.symm (x.val,0)) =
      (((F) ((F).symm (x,0))).1.val, ((F) ((F).symm (x,0))).2.val)
    rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
    rfl
  · intro x
    apply Subtype.ext
    apply E.injective
    change E (E.symm (0,x.val)) =
      (((F) ((F).symm (0,x))).1.val, ((F) ((F).symm (0,x))).2.val)
    rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
    rfl
  exact (existsUnique_opposite_harishChandra_projection_positive D.h D.positiveElement
    D.regular).exists.choose_spec

end ClassicalFPP.SectionTen.ProductSystem
