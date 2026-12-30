import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRealization
import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.ProductRationalIsotypic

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

open ABPTV
open scoped Classical

variable {A₀ V W : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] (K : CompactRealization A₀)
    (τ : CompactType A₀) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A₀ V)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "iτ" => Quotient.mk (CompactType.isomorphismSetoid A₀) τ

/-- Projection onto the full τ-isotypic space of a rational compact module. -/
def projectType : Module.End ℂ V :=
  ((iτ).out.isotypic c).subtype.comp
    (CompactType.isotypicProjection K.algebraicPoints K.linearlyReductive c (iτ))

include K in
private theorem out_isotypic : (iτ).out.isotypic c = τ.isotypic c := by
  letI := (iτ).out.action
  letI := τ.action
  obtain ⟨f,hf⟩ := (CompactType.isomorphismSetoid_iff K.algebraicPoints (iτ).out τ).mp
    (Quotient.mk_out (s := CompactType.isomorphismSetoid A₀) τ)
  let e : Representation.Equiv ((pointRepresentation (iτ).out.action).comp K.complexPoints)
      ((pointRepresentation τ.action).comp K.complexPoints) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective f.toLinearMap hf)
      (fun k ↦ LinearMap.ext fun v ↦
        (atPoint_natural (K.complexPoints k).ofConv _ f.map_coact v).symm)
  rw [compactType_isotypic_eq_point_isotypic K.complexPoints K.separating,
    compactType_isotypic_eq_point_isotypic K.complexPoints K.separating]
  exact (isotypic_source_equiv_eq e _).symm

theorem projectType_mem (v : V) : projectType K τ c v ∈ τ.isotypic c := by
  rw [← out_isotypic K τ c]
  exact (CompactType.isotypicProjection K.algebraicPoints K.linearlyReductive c (iτ) v).property

theorem projectType_restrict (v : V) (hv : v ∈ τ.isotypic c) :
    projectType K τ c v = v := by
  rw [← out_isotypic K τ c] at hv
  refine (CompactType.isotypicProjection_restrict K.algebraicPoints K.linearlyReductive
    c (iτ) (iτ) ⟨v,hv⟩).trans ?_
  rw [if_pos rfl]

/-- The isotypic projection commutes with every rational compact intertwiner. -/
theorem projectType_natural (d : RationalRepresentation A₀ W)
    (f : V →ₗ[ℂ] W) (hf : f.rTensor A ∘ₗ c.coact = d.coact ∘ₗ f) (v : V) :
    projectType K τ d (f v) = f (projectType K τ c v) :=
  CompactType.isotypicProjection_natural K.algebraicPoints K.linearlyReductive
    f hf (iτ) v

/-- Evaluation at a point and its compact translates separate the target.
Consequently the projection of an intertwiner vanishes precisely when its
evaluation on the corresponding isotypic component vanishes. -/
theorem projectType_detect (d : RationalRepresentation A₀ W)
    (f : V →ₗ[ℂ] W) (hf : f.rTensor A ∘ₗ c.coact = d.coact ∘ₗ f)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : W →ₗ[ℂ] E)
    (hs : ∀ w, (∀ k, ev (atPoint (K.complexPoints k).ofConv d w) = 0) → w = 0) :
    (projectType K τ d).comp f ≠ 0 ↔ (ev.comp f).comp (projectType K τ c) ≠ 0 := by
  have he : (projectType K τ d).comp f = f.comp (projectType K τ c) :=
    LinearMap.ext (projectType_natural K τ c d f hf)
  rw [he]
  apply not_congr
  constructor
  · intro h
    rw [LinearMap.comp_assoc, h, LinearMap.comp_zero]
  intro h
  apply LinearMap.ext
  intro v
  let x := projectType K τ c v
  change f x = 0
  apply hs
  intro k
  rw [atPoint_natural (K.complexPoints k).ofConv _ hf]
  letI := c
  let B := τ.isotypicComodule c
  have hx : x ∈ B := by
    change x ∈ B.toSubmodule
    simpa only [B, CompactType.isotypicComodule_toSubmodule] using projectType_mem K τ c v
  let y := atPoint (K.complexPoints k).ofConv c x
  have hy : y ∈ τ.isotypic c := by
    rw [← CompactType.isotypicComodule_toSubmodule]
    exact B.rid_lTensor_coact_mem (K.complexPoints k).ofConv.toLinearMap hx
  have eq := LinearMap.congr_fun h y
  rw [LinearMap.comp_apply, projectType_restrict K τ c y hy] at eq
  exact eq

end ClassicalFPP.SectionThree
