import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneIdentifyLinear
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

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


namespace PlaneFibre
variable (U : EvenRow l u) (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i)
    (ht : U.HasTorus H)
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (T : PlaneFibre l u F e θ δ b H c d)



local notation "W" => polarization F e (fun _ ↦ θ) Finset.univ
local notation "E" => TensorProduct.lift b


variable {G₁ : Type} [Group G₁] (β : Representation ℂ G₁ R) [IsIrreducible β]
    (hs : Function.Bijective (TensorProduct.lift b))
    (g : letI := c; letI := d; Hom ℂ B M L)
    (hg : letI := c; letI := d; g ≠ 0)
    (hβ : ∀ a, ∃ k : B →ₐ[ℂ] ℂ,
      (∀ i v, rowAction c (T.rotation i) (atPoint k c v) =
        atPoint k c (rowAction c (T.rotation i) v)) ∧
      ∀ z, T.pr 1 0 (atPoint k d z) = β a (T.pr 1 0 z))


include ht hl hθ hdim hs hg hβ in
theorem identify :
    ∃ S : PlaneFibre l u F e θ β b H c d, S.rotation = T.rotation := by
  let _ := c
  let _ := d
  let j := (T.pr 1 0).comp (g.toLinearMap.comp ((b u).comp (W).subtype))
  have equiv (a : G₁) : ∃ k : B →ₐ[ℂ] ℂ,
      (∀ z, T.pr 1 0 (atPoint k d z) = β a (T.pr 1 0 z)) ∧
      ∀ x : W, ∃ y : W, atPoint k c (b u x.val) = b u y.val ∧ β a (j x) = j y := by
    obtain ⟨k,hk,he⟩ := hβ a
    refine ⟨k,he,fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := T.preserves U hθ hl ht hs _ hk x
    refine ⟨y,hy,?_⟩
    change β a (T.pr 1 0 (g (b u x.val))) = T.pr 1 0 (g (b u y.val))
    rw [← he,show atPoint k d (g (b u x.val)) = g (atPoint k c (b u x.val)) from atPoint_natural k g.toLinearMap g.map_coact _,hy]
  have hd : finrank ℂ (W) = finrank ℂ R := by
    have h := polarization.dimension F e (fun _ ↦ θ) (fun _ ↦ hθ) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← hdim] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  have hn : ∃ x, j x ≠ 0 := T.has_leading U hθ hl ht hs g hg
  let J := fun (a : G₁) (k : B →ₐ[ℂ] ℂ) ↦ ∀ z, T.pr 1 0 (atPoint k d z) = β a (T.pr 1 0 z)
  obtain ⟨f,hf⟩ := identify_linear β j ((b u).comp (W).subtype) (fun k ↦ atPoint k c) J hd hn equiv
  refine ⟨⟨T.pr,T.separate,T.rotation,T.source,T.weight,T.reverse,
    (W).subtype.comp f.toLinearMap, (W).subtype_injective.comp f.injective,
    fun z ↦ (f z).property,fun a ↦ ?_⟩,rfl⟩
  obtain ⟨k,hk,e⟩ := hf a
  exact ⟨k,e,hk⟩

#print axioms identify
end PlaneFibre
end ClassicalFPP.SectionSeven
