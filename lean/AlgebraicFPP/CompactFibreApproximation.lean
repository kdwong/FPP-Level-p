import SharedGK.Modules.Basic
import ClassicalFPP.CompactCosets
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open MeasureTheory TopologicalSpace
open scoped Classical

variable {A K : Type} [CommRing A] [Algebra ℝ A] [TopologicalSpace K] [CompactSpace K]
  (p : K → A →ₐ[ℝ] ℝ) (hp : ∀ a, Continuous fun k ↦ p k a)
  (f : K → ℝ) (hf : Continuous f) (he : ∀ k l, p k = p l → f k = f l)

include hf he hp in
/-- A continuous function constant on the fibres of a family of real
points is a uniform limit of regular functions of those points. -/
theorem uniform_fibre_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ∀ k, |p k a - f k| < ε := by
  let e : (A →ₐ[ℝ] ℝ) → (A → ℝ) := fun g a ↦ g a
  letI : TopologicalSpace (A →ₐ[ℝ] ℝ) := TopologicalSpace.induced e inferInstance
  have hi : Topology.IsEmbedding e :=
    ⟨⟨rfl⟩,fun _ _ h ↦ AlgHom.ext (congrFun h)⟩
  letI : T2Space (A →ₐ[ℝ] ℝ) := hi.t2Space
  have hc : Continuous p := continuous_induced_rng.mpr (continuous_pi hp)
  let S := Set.range p
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let u : K → S := Set.rangeFactorization p
  have hu : Continuous u := hc.subtype_mk _
  have hs : Function.Surjective u := Set.rangeFactorization_surjective
  choose v hv using hs
  let g : S → ℝ := f ∘ v
  have hg (k : K) : g (u k) = f k := he _ _ (congrArg Subtype.val (hv (u k)))
  have hgc : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro t ht
    have h : g ⁻¹' t = u '' (f ⁻¹' t) := by
      ext s
      constructor
      · intro h
        exact ⟨v s,h,hv s⟩
      · rintro ⟨k,hk,rfl⟩
        change g (u k) ∈ t
        rwa [hg]
    rw [h]
    exact hu.isClosedMap _ (ht.preimage hf)
  let r : A →ₐ[ℝ] C(S, ℝ) :=
    { toFun := fun a ↦
        ⟨fun x ↦ x.val a,(continuous_apply a).comp (hi.continuous.comp continuous_subtype_val)⟩
      map_one' := ContinuousMap.ext fun x ↦ map_one x.val
      map_mul' := fun a b ↦ ContinuousMap.ext fun x ↦ map_mul x.val a b
      map_zero' := ContinuousMap.ext fun x ↦ map_zero x.val
      map_add' := fun a b ↦ ContinuousMap.ext fun x ↦ map_add x.val a b
      commutes' := fun a ↦ ContinuousMap.ext fun x ↦ x.val.commutes a }
  have hsep : r.range.SeparatesPoints := by
    intro x y hxy
    by_contra! h
    apply hxy
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    exact h (r a) ⟨r a,⟨a,rfl⟩,rfl⟩
  obtain ⟨b,hb⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    r.range hsep g hgc ε hε
  obtain ⟨a,ha⟩ := b.property
  refine ⟨a,fun k ↦ ?_⟩
  have hx : ‖b.val (u k) - g (u k)‖ < ε := hb (u k)
  rw [← ha,Real.norm_eq_abs,hg] at hx
  exact hx

end CompactQuotient
end ABPTV
end ClassicalFPP
