import SharedGK.Modules.Basic
import AlgebraicFPP.RationalProjector
import ClassicalFPP.RationalIsotypicExhaustion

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

/-- A compact projection is detected precisely when a vector in
one copy of the given simple type is detected. -/
theorem projectType_nonzero_iff (φ : V →ₗ[ℂ] W) :
    φ.comp (projectType K τ c) ≠ 0 ↔
      (letI := τ.action
       letI := c
       ∃ (f : TauCeti.Comodule.Hom ℂ A (Fin τ.dim → ℂ) V) (v : Fin τ.dim → ℂ), φ (f v) ≠ 0) := by
  letI := τ.action
  letI := c
  constructor
  · intro h
    by_contra! hn
    have ht : τ.isotypic c ≤ LinearMap.ker φ := by
      apply iSup_le
      intro f x hx
      obtain ⟨v,rfl⟩ := hx
      exact hn f v
    apply h
    exact LinearMap.ext fun x ↦ ht (projectType_mem K τ c x)
  · rintro ⟨f,v,hv⟩ h
    have hx : f v ∈ τ.isotypic c := by
      exact (le_iSup (fun g : TauCeti.Comodule.Hom ℂ A (Fin τ.dim → ℂ) V ↦
        LinearMap.range g.toLinearMap) f) (show f v ∈ LinearMap.range f.toLinearMap from ⟨v,rfl⟩)
    have he := LinearMap.congr_fun h (f v)
    rw [LinearMap.comp_apply,projectType_restrict K τ c _ hx] at he
    exact hv he

/-- If the test map is nonzero, at least one compact type detects
it. There is no finiteness hypothesis on the ambient representation. -/
theorem exists_detecting_type (φ : V →ₗ[ℂ] W) (hφ : φ ≠ 0) :
    ∃ δ : CompactType A₀, φ.comp (projectType K δ c) ≠ 0 := by
  by_contra! h
  have ht : (⊤ : Submodule ℂ V) ≤ LinearMap.ker φ := by
    rw [← CompactType.iSup_isotypic_eq_top c K.linearlyReductive]
    apply iSup_le
    intro δ v hv
    change φ v = 0
    have he := LinearMap.congr_fun (h δ) v
    rw [LinearMap.comp_apply,projectType_restrict K δ c v hv] at he
    exact he
  exact hφ (LinearMap.ext fun v ↦ ht (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))

end ClassicalFPP.SectionThree
