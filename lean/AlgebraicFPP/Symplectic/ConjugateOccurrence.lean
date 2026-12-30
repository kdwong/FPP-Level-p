import AlgebraicFPP.Symplectic.ConjugateCompact

/-! A semilinear change on the compact type and on the module preserves occurrence. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactType
variable {A V W : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "B" => ℂ ⊗[ℝ] A
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

theorem occurs_of_semilinear {τ σ : CompactType A} {c : RationalRepresentation A V}
    {d : RationalRepresentation A W}
    (γ : CoordinateConjugation (B)) (sep : AlgebraicPointsSeparate (B))
    (e : (Fin τ.dim → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin σ.dim → ℂ))
    (a : V ≃ₛₗ[starRingEnd ℂ] W)
    (he : ∀ (k : Pts) u,
      atPoint k.ofConv σ.action (e u) = e (atPoint (γ.point k).ofConv τ.action u))
    (ha : ∀ (k : Pts) v, atPoint k.ofConv d (a v) = a (atPoint (γ.point k).ofConv c v))
    (h : τ.Occurs c) : σ.Occurs d := by
  letI := τ.action
  letI := c
  letI := σ.action
  letI := d
  obtain ⟨f,hf⟩ := h
  let g : (Fin σ.dim → ℂ) →ₗ[ℂ] W :=
    a.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap)
  have ge (u) : g (e u) = a (f.toLinearMap u) := by
    change a (f.toLinearMap (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have hg : g.rTensor (B) ∘ₗ σ.action.coact = d.coact ∘ₗ g := by
    apply colinear_of_algebraicPoints sep
    intro p u
    obtain ⟨u,rfl⟩ := e.surjective u
    let k : Pts := toConv p
    change g (atPoint k.ofConv σ.action (e u)) = atPoint k.ofConv d (g (e u))
    rw [he,ge,ge,ha,atPoint_natural (γ.point k).ofConv f.toLinearMap f.map_coact]
  refine ⟨⟨g,hg⟩,?_⟩
  change g ≠ 0
  intro h0
  apply hf
  apply LinearMap.ext
  intro u
  apply a.injective
  rw [← ge,h0,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem occurs_iff_of_semilinear {τ σ : CompactType A} {c : RationalRepresentation A V}
    {d : RationalRepresentation A W}
    (γ : CoordinateConjugation (B)) (sep : AlgebraicPointsSeparate (B))
    (e : (Fin τ.dim → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin σ.dim → ℂ))
    (a : V ≃ₛₗ[starRingEnd ℂ] W)
    (he : ∀ (k : Pts) u,
      atPoint k.ofConv σ.action (e u) = e (atPoint (γ.point k).ofConv τ.action u))
    (ha : ∀ (k : Pts) v, atPoint k.ofConv d (a v) = a (atPoint (γ.point k).ofConv c v))
    : τ.Occurs c ↔ σ.Occurs d := by
  refine ⟨occurs_of_semilinear γ sep e a he ha, occurs_of_semilinear γ sep e.symm a.symm ?_ ?_⟩
  · intro k u
    obtain ⟨u,rfl⟩ := e.surjective u
    rw [e.symm_apply_apply,he,γ.point_involutive,e.symm_apply_apply]
  intro k v
  obtain ⟨v,rfl⟩ := a.surjective v
  rw [a.symm_apply_apply,ha,γ.point_involutive,a.symm_apply_apply]

end ClassicalFPP.CompactType
