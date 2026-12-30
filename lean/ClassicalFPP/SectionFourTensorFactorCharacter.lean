import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Exact infinitesimal characters pass to actual factors in an injective tensor realization. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- An injective tensor realization and a nonzero spectator vector transfer
the exact central character to the first actual factor. -/
theorem tensorFactor_hasInfinitesimalCharacter
    {L V W Z : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (e : L →ₗ⁅ℂ⁆ Module.End ℂ Z)
    (E : V ⊗[ℂ] W →ₗ[ℂ] Z) (hE : Function.Injective E)
    (hLie : ∀ (x : L) (v : V) (w : W), E (d x v ⊗ₜ[ℂ] w) = e x (E (v ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter e χ) : HasInfinitesimalCharacter d χ := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let J : V →ₗ[ℂ] Z := E.comp ((TensorProduct.mk ℂ V W).flip w)
  have hJ : Function.Injective J := by
    intro v v' he
    have ht : v ⊗ₜ[ℂ] w = v' ⊗ₜ[ℂ] w := hE he
    have hc := congrArg (fun t : V ⊗[ℂ] W ↦
      TensorProduct.rid ℂ V (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) f t)) ht
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hf, TensorProduct.rid_tmul,
      one_smul] using hc
  have hJL (x : L) (v : V) : J (d x v) = e x (J v) := hLie x v w
  have hU (a : UniversalEnvelopingAlgebra ℂ L) (v : V) :
      J (lift ℂ d a v) = lift ℂ e a (J v) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | ι x => simpa only [lift_ι_apply] using hJL x v
    | algebraMap z => simp only [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, map_smul, map_one]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
  exact hχ.of_injective J hJ hU

end ClassicalFPP.SectionFour
