import ClassicalFPP.SectionTenProductCharacter
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Infinitesimal characters of irreducible tensor factors. -/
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


attribute [local instance 100] LieRing.ofAssociativeRing

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Nontrivial U] [Nontrivial V]

/-- The infinitesimal characters of both factors are determined by that
of the tensor representation. There is no regularity hypothesis. -/
theorem tensor_character (π : L →ₗ⁅ℂ⁆ Module.End ℂ U) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ : N →ₗ⁅ℂ⁆ Module.End ℂ W) (F : U ⊗[ℂ] V →ₗ[ℂ] W) (hi : Function.Injective F)
    (hF : ∀ z t u v, F (π z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] σ t v) = ρ (E.symm (z,t)) (F (u ⊗ₜ[ℂ] v)))
    (Λ : (positive E C D).DominantRealParameter)
    (hχ : HasInfinitesimalCharacter ρ Λ.centralCharacter) :
    HasInfinitesimalCharacter π (firstParameter E C D Λ).centralCharacter ∧
    HasInfinitesimalCharacter σ (secondParameter E C D Λ).centralCharacter := by
  rw [← first_character,← second_character]
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    let j := (TensorProduct.mk ℂ U V).flip v
    have hinj : Function.Injective j := by
      intro x y he
      change x ⊗ₜ[ℂ] v = y ⊗ₜ[ℂ] v at he
      simpa only [LinearMap.lTensor_tmul,hl,TensorProduct.rid_tmul,one_smul] using
        congrArg (fun w ↦ TensorProduct.rid ℂ U (l.lTensor U w)) he
    refine character_of_embedding _ (first_spans E) π ρ _ hχ (F.comp j) (hi.comp hinj) ?_
    intro z u
    change F (π z u ⊗ₜ[ℂ] v) = ρ (E.symm (z,0)) (F (u ⊗ₜ[ℂ] v))
    simpa only [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] using hF z 0 u v
  obtain ⟨u,hu⟩ := exists_ne (0 : U)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  let j := TensorProduct.mk ℂ U V u
  have hinj : Function.Injective j := by
    intro x y he
    change u ⊗ₜ[ℂ] x = u ⊗ₜ[ℂ] y at he
    simpa only [LinearMap.rTensor_tmul,hl,TensorProduct.lid_tmul,one_smul] using
      congrArg (fun w ↦ TensorProduct.lid ℂ V (l.rTensor V w)) he
  refine character_of_embedding _ (second_spans E) σ ρ _ hχ (F.comp j) (hi.comp hinj) ?_
  intro z v
  change F (u ⊗ₜ[ℂ] σ z v) = ρ (E.symm (0,z)) (F (u ⊗ₜ[ℂ] v))
  simpa only [map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add] using hF 0 z u v

end ClassicalFPP.SectionTen.ProductSystem
