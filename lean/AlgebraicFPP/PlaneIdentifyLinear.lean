import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSourceLeading
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Identification of the residual action on the joint highest eigenspace. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneFibre
variable {X R M I G : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup R] [Module ℂ R] [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (β : Representation ℂ G R) [IsIrreducible β]
    (j : X →ₗ[ℂ] R) (b : X →ₗ[ℂ] M) (T : I → End ℂ M)

theorem identify_linear (C : G → I → Prop)
    (hd : finrank ℂ X = finrank ℂ R) (hn : ∃ x, j x ≠ 0)
    (equiv : ∀ a, ∃ k, C a k ∧ ∀ x, ∃ y, T k (b x) = b y ∧ β a (j x) = j y) :
    ∃ f : R ≃ₗ[ℂ] X, ∀ a, ∃ k, C a k ∧ ∀ z, b (f (β a z)) = T k (b (f z)) := by
  obtain ⟨x,hne⟩ := hn
  let S : Subrepresentation β := ⟨j.range,fun a z hz ↦ by
    obtain ⟨v,rfl⟩ := hz
    obtain ⟨k,_,e⟩ := equiv a
    obtain ⟨y,_,hy⟩ := e v
    exact ⟨y,hy.symm⟩⟩
  have hs' : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (fun hz ↦ hne (by
    have h : j x ∈ S.toSubmodule := ⟨x,rfl⟩
    rw [hz] at h
    exact h))
  have hsur : Function.Surjective j := LinearMap.range_eq_top.mp
    (congrArg Subrepresentation.toSubmodule hs')
  let f := LinearEquiv.ofBijective j
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hsur,hsur⟩
  refine ⟨f.symm,fun a ↦ ?_⟩
  obtain ⟨k,hk,e⟩ := equiv a
  refine ⟨k,hk,fun z ↦ ?_⟩
  obtain ⟨y,he,hy⟩ := e (f.symm z)
  change β a (f (f.symm z)) = f y at hy
  rw [f.apply_symm_apply] at hy
  rw [hy,f.symm_apply_apply]
  exact he.symm

#print axioms identify_linear
end ClassicalFPP.SectionSeven.PlaneFibre
