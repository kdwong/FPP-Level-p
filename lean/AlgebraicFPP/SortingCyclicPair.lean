import SharedGK.Modules.Basic
import ClassicalFPP.DeformationEnvelopingSpan
import ClassicalFPP.SectionThreeGramSpecialization

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

private local instance source_additive
    {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

open scoped MonoidAlgebra

private local instance sortingLineReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance sortingLineTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V


variable {K l U J J' : Type*} [Group K] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup J] [Module ℂ J] [AddCommGroup J'] [Module ℂ J']
  {κ : Representation ℂ K J} {κ' : Representation ℂ K J'}
  {μ : Representation ℂ K U}

local notation "𝒰" => UniversalEnvelopingAlgebra ℂ l

/-- A common Gram matrix on the enveloping translates determines the
whole simple constituent. The induced isometry intertwines both actions. -/
theorem sorting_cyclic_isometry
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ J) (σ' : l →ₗ⁅ℂ⁆ Module.End ℂ J')
    [IsSimpleModule (jointActionAlgebra κ σ) J]
    [IsSimpleModule (jointActionAlgebra κ' σ') J']
    (a : K → l → l)
    (hc : ∀ k X v, κ k (σ X v) = σ (a k X) (κ k v))
    (hc' : ∀ k X v, κ' k (σ' X v) = σ' (a k X) (κ' k v))
    (i : μ.IntertwiningMap κ) (i' : μ.IntertwiningMap κ')
    (hi : ∃ u, i u ≠ 0) (hi' : ∃ u, i' u ≠ 0)
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hG : ∀ (D E : 𝒰) u v, H (lift ℂ σ D (i u)) (lift ℂ σ E (i v)) =
      H' (lift ℂ σ' D (i' u)) (lift ℂ σ' E (i' v))) :
    ∃ e : J ≃ₗ[ℂ] J', (∀ u, e (i u) = i' u) ∧
      (∀ x y, H x y = H' (e x) (e y)) ∧
      (∀ X x, e (σ X x) = σ' X (e x)) ∧ ∀ k x, e (κ k x) = κ' k (e x) := by
  let f (p : 𝒰 × U) := lift ℂ σ p.1 (i p.2)
  let f' (p : 𝒰 × U) := lift ℂ σ' p.1 (i' p.2)
  have hf : Submodule.span ℂ (Set.range f) = ⊤ :=
    enveloping_seed_span_eq_top κ σ a hc i.toLinearMap hi
      (fun k u ↦ ⟨μ k u,i.isIntertwining _ _ k u⟩)
  have hf' : Submodule.span ℂ (Set.range f') = ⊤ :=
    enveloping_seed_span_eq_top κ' σ' a hc' i'.toLinearMap hi'
      (fun k u ↦ ⟨μ k u,i'.isIntertwining _ _ k u⟩)
  obtain ⟨e,he,hb,_⟩ := selected_quotient_indices_of_equal_spanning_gram
    f' f hf' hf H' H hH' hH (fun p q ↦ hG p.1 q.1 p.2 q.2)
  have hu (u : U) : e (i u) = i' u := by simpa [f,f'] using he (1,u)
  have hg (X : l) (x : J) : e (σ X x) = σ' X (e x) := by
    have hx : x ∈ Submodule.span ℂ (Set.range f) := hf.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨D,u⟩,rfl⟩ := hy
      rw [he]
      simpa only [f,f',map_mul,Module.End.mul_apply,lift_ι_apply] using he (ι ℂ X * D,u)
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | smul c x _ hx => simp only [map_smul,hx]
  refine ⟨e,hu,hb,hg,?_⟩
  intro k x
  have hD (D : 𝒰) (v : J) (hv : e (κ k v) = κ' k (e v)) :
      e (κ k (lift ℂ σ D v)) = κ' k (e (lift ℂ σ D v)) := by
    induction D using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» Y => rw [lift_ι_apply,hc,hg,hg,hc',hv]
    | algebraMap c => simp [hv]
    | add D E hD hE => simp only [map_add,LinearMap.add_apply,hD _ hv,hE _ hv]
    | mul D E hD hE => simpa only [map_mul,Module.End.mul_apply] using hD _ (hE v hv)
  have hx : x ∈ Submodule.span ℂ (Set.range f) := hf.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨D,u⟩,rfl⟩ := hy
    apply hD D (i u)
    rw [← i.isIntertwining,hu,hu,i'.isIntertwining]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul c x _ hx => simp only [map_smul,hx]

end ClassicalFPP.SectionThree
