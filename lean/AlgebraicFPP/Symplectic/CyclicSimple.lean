import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FockCyclic
import AlgebraicFPP.Symplectic.CyclicImage

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open Oscillator
variable {B : Type} [CommRing B] [Bialgebra ℂ B]
variable {σ : Type} [Fintype σ]
local notation "P" => MvPolynomial σ ℂ

/-- A cyclic Lie representation is jointly simple as soon as every nonzero
invariant vector subspace of its image contains its generating vector. -/
theorem simple_of_generator (hv : v ≠ 0)
    (h : ∀ S : Submodule ℂ V, S ≠ ⊥ → S ≤ LinearMap.range (orbit r v) →
      (∀ x, ∀ p ∈ S, r x p ∈ S) → v ∈ S)
    (c : TauCeti.Comodule ℂ B (LinearMap.range (orbit r v))) :
    JointlySimple c (action r v) := by
  let W := LinearMap.range (orbit r v)
  let _ := c
  refine ⟨⟨generator r v, 0, generator_nonzero r v hv⟩, fun S hs ↦ ?_⟩
  let T : Submodule ℂ V := S.carrier.map W.subtype
  have stable : ∀ x, ∀ p ∈ T, r x p ∈ T := by
    rintro x _ ⟨p,hp,rfl⟩
    exact ⟨action r v x p,hs x p hp,rfl⟩
  by_cases hb : T = ⊥
  · left
    apply TauCeti.Subcomodule.ext
    intro p
    rw [TauCeti.Subcomodule.mem_bot]
    refine ⟨fun hp ↦ ?_, fun e ↦ e.symm ▸ S.carrier.zero_mem⟩
    have hm : W.subtype p ∈ T := ⟨p,hp,rfl⟩
    rw [hb,Submodule.mem_bot] at hm
    exact Subtype.ext hm
  right
  have ht : T ≤ W := by
    rintro _ ⟨p,_,rfl⟩
    exact p.property
  have hw : W ≤ T := least r v T (h T hb ht stable) stable
  apply TauCeti.Subcomodule.ext
  intro p
  refine ⟨fun _ ↦ TauCeti.Subcomodule.mem_top _, fun _ ↦ ?_⟩
  obtain ⟨q,hq,he⟩ := hw p.property
  exact (Subtype.ext he : q = p) ▸ hq

/-- Simplicity of the cyclic oscillator representation follows from
positivity, invariance under the real Lie algebra and the degree element. -/
theorem simple_polynomials {T : Type*} (a : T → g)
    (r : g →ₗ⁅ℂ⁆ Module.End ℂ P)
    (hspan : ∀ S : Submodule ℂ P, (∀ t, ∀ p ∈ S, r (a t) p ∈ S) →
      ∀ x, ∀ p ∈ S, r x p ∈ S)
    (hskew : ∀ t p q, form (r (a t) p) q = -form p (r (a t) q))
    (z : g) (b : ℂ) (hz : ∀ p, r z p = euler σ p + b • p)
    (c : TauCeti.Comodule ℂ B (LinearMap.range (orbit r (1 : P)))) :
    JointlySimple c (action r 1) := by
  apply simple_of_generator r 1 one_ne_zero
  intro S hs hsub hstable
  apply one_mem_of_cyclic (fun t ↦ r (a t)) hskew S hs (fun t ↦ hstable (a t))
  · intro p hp
    have h := S.sub_mem (hstable z p hp) (S.smul_mem b hp)
    rwa [hz, add_sub_cancel_right] at h
  intro W hw hw'
  exact hsub.trans (least r 1 W hw (hspan W hw'))

end ClassicalFPP.CyclicSpace
