import ClassicalFPP.SelectedLowestTypeNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra

namespace ClassicalFPP.SectionThree

/-- A compact type of multiplicity one cannot survive in both factors
of a quotient which is a direct product. -/
theorem product_quotient_not_surjective_of_multiplicity_one
    {K F V J₁ J₂ : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup J₁] [Module ℂ J₁]
    [AddCommGroup J₂] [Module ℂ J₂]
    (μ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (η₁ : Representation ℂ K J₁) (η₂ : Representation ℂ K J₂)
    [IsSemisimpleRepresentation ρ]
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (q₁ : ρ.IntertwiningMap η₁) (q₂ : ρ.IntertwiningMap η₂)
    (hμ₁ : Occurs μ η₁) (hμ₂ : Occurs μ η₂) :
    ¬ Function.Surjective (q₁.prod q₂) := by
  intro hsurj
  obtain ⟨f₁, hf₁⟩ := hμ₁
  obtain ⟨f₂, hf₂⟩ := hμ₂
  let Q := q₁.prod q₂
  let a := (IntertwiningMap.inl ℂ η₁ η₂).comp f₁
  let b := (IntertwiningMap.inr ℂ η₁ η₂).comp f₂
  letI : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  have hlift (f : μ.IntertwiningMap (η₁.prod η₂)) :
      ∃ g : μ.IntertwiningMap ρ, Q.comp g = f := by
    obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property
      (IntertwiningMap.equivLinearMapAsModule _ _ Q) hsurj
      (IntertwiningMap.equivLinearMapAsModule _ _ f)
    exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm g,
      IntertwiningMap.ext (LinearMap.ext fun u ↦ LinearMap.congr_fun hg u)⟩
  obtain ⟨g₁, hg₁⟩ := hlift a
  obtain ⟨g₂, hg₂⟩ := hlift b
  have ha : a ≠ 0 := by
    intro hz
    apply hf₁
    ext u
    exact congrArg Prod.fst (DFunLike.congr_fun hz u)
  have hg₁ne : g₁ ≠ 0 := by
    intro hz
    apply ha
    rw [← hg₁, hz]
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    change Q (0 : V) = 0
    exact map_zero Q
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' g₁ hg₁ne).mp hm g₂
  apply hf₂
  ext u
  have h₁ : q₂ (g₁ u) = 0 := congrArg Prod.snd (DFunLike.congr_fun hg₁ u)
  have h₂ : q₂ (g₂ u) = f₂ u := congrArg Prod.snd (DFunLike.congr_fun hg₂ u)
  have hcu : c • g₁ u = g₂ u := DFunLike.congr_fun hc u
  calc
    f₂ u = q₂ (g₂ u) := h₂.symm
    _ = q₂ (c • g₁ u) := congrArg q₂ hcu.symm
    _ = 0 := by rw [map_smul, h₁, smul_zero]

section AlgebraQuotients

variable {A K F V J₁ J₂ : Type*} [Ring A] [Algebra ℂ A] [Group K]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup J₁] [Module ℂ J₁] [Module A J₁] [IsScalarTower ℂ A J₁]
  [AddCommGroup J₂] [Module ℂ J₂] [Module A J₂] [IsScalarTower ℂ A J₂]
  (κ : K →* A) (μ : Representation ℂ K F)
  [hsemi : IsSemisimpleRepresentation (algebraActionRepresentation κ V)]
  (hm : Module.finrank ℂ (μ.IntertwiningMap (algebraActionRepresentation κ V)) = 1)

include hm hsemi

/-- If the second quotient is simple and both quotients contain the
distinguished type, its quotient map annihilates the kernel of the first.
This is the multiplicity-one alternative in the subdirect product argument. -/
theorem selected_quotient_kernel_le_of_multiplicity_one
    [IsSimpleModule A J₂]
    (q₁ : V →ₗ[A] J₁) (q₂ : V →ₗ[A] J₂)
    (hq₁ : Function.Surjective q₁)
    (hμ₁ : Occurs μ (algebraActionRepresentation κ J₁))
    (hμ₂ : Occurs μ (algebraActionRepresentation κ J₂)) : q₁.ker ≤ q₂.ker := by
  let P := (q₂.comp q₁.ker.subtype).range
  rcases eq_bot_or_eq_top P with hbot | htop
  · intro v hv
    change q₂ v = 0
    have hmem : q₂ v ∈ P := ⟨⟨v, hv⟩, rfl⟩
    simpa only [hbot, Submodule.mem_bot] using hmem
  · exfalso
    let Q₁ := algebraActionIntertwiner κ q₁
    let Q₂ := algebraActionIntertwiner κ q₂
    apply product_quotient_not_surjective_of_multiplicity_one μ
      (algebraActionRepresentation κ V) (algebraActionRepresentation κ J₁)
      (algebraActionRepresentation κ J₂) hm Q₁ Q₂ hμ₁ hμ₂
    rintro ⟨x, y⟩
    obtain ⟨v, hv⟩ := hq₁ x
    have hmem : y - q₂ v ∈ P := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := hmem
    refine ⟨v + u.val, ?_⟩
    apply Prod.ext
    · change q₁ (v + u.val) = x
      rw [map_add, hv, show q₁ u.val = 0 from u.property, add_zero]
    · change q₂ (v + u.val) = y
      rw [map_add]
      change q₂ v + q₂ u.val = y
      change q₂ u.val = y - q₂ v at hu
      rw [hu]
      abel

/-- The irreducible quotient containing a multiplicity-one compact type
is unique, including its algebra action. The isomorphism is characterized
by the two quotient maps; no equality of infinitesimal characters is used. -/
theorem selected_quotient_equiv_of_multiplicity_one
    [IsSimpleModule A J₁] [IsSimpleModule A J₂]
    (q₁ : V →ₗ[A] J₁) (q₂ : V →ₗ[A] J₂)
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (hμ₁ : Occurs μ (algebraActionRepresentation κ J₁))
    (hμ₂ : Occurs μ (algebraActionRepresentation κ J₂)) :
    ∃ e : J₁ ≃ₗ[A] J₂, ∀ v, e (q₁ v) = q₂ v := by
  have h₁₂ := selected_quotient_kernel_le_of_multiplicity_one κ μ hm q₁ q₂ hq₁ hμ₁ hμ₂
  have h₂₁ := selected_quotient_kernel_le_of_multiplicity_one κ μ hm q₂ q₁ hq₂ hμ₂ hμ₁
  have hk : q₁.ker = q₂.ker := le_antisymm h₁₂ h₂₁
  let e := (q₁.quotKerEquivOfSurjective hq₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (q₂.quotKerEquivOfSurjective hq₂))
  refine ⟨e, fun v ↦ ?_⟩
  simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

end AlgebraQuotients
end ClassicalFPP.SectionThree
