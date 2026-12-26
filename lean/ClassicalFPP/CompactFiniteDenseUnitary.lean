import ClassicalFPP.FiniteIsotypicEvaluation
import ClassicalFPP.RationalFinitePointMultiplicity
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction

set_option autoImplicit false

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace

namespace ClassicalFPP

universe u

/-- A dense, locally finite, admissible subrepresentation of a unitary
representation contains every compact-finite vector. Admissibility here is
finite multiplicity for every finite-dimensional source representation. -/
theorem range_eq_kFiniteVectors_of_dense_admissible
    {K V H : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ K V} {σ : Representation ℂ K H}
    (a : ρ.IntertwiningMap σ) (ha : Function.Injective a) (hd : DenseRange a)
    (hu : ∀ k x, ‖σ k x‖ = ‖x‖) (hfin : ∀ v, v ∈ kFiniteVectors ρ)
    (hm : ∀ S : Subrepresentation σ, Module.Finite ℂ S.toSubmodule →
      Module.Finite ℂ (S.toRepresentation.IntertwiningMap ρ)) :
    a.range = kFiniteVectors σ := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact map_mem_kFiniteVectors a (hfin v)
  · intro x hx
    obtain ⟨S, hxS, hS⟩ := hx
    let := hS
    let := hm S hS
    let B := a.toLinearMap.comp (multiplicityEvaluation S.toRepresentation ρ)
    let U := LinearMap.range B
    let : Module.Finite ℂ U := Module.Finite.range B
    have hU : IsClosed (U : Set H) := U.closed_of_finiteDimensional
    have hxU : x ∈ closure (U : Set H) := Metric.mem_closure_iff.mpr (by
      intro ε hε
      obtain ⟨v, hv⟩ := hd.exists_dist_lt x hε
      obtain ⟨D, hvD, hD⟩ := hfin v
      let := hD
      let j : D.toRepresentation.IntertwiningMap σ :=
        ⟨a.toLinearMap.comp D.toSubmodule.subtype, fun k ↦
          LinearMap.ext fun z ↦ a.isIntertwining ρ σ k z.val⟩
      let W := j.range
      let W₀ := W.toSubmodule
      let : Module.Finite ℂ W₀ := Module.Finite.range j.toLinearMap
      have haW : ∀ z, W₀.starProjection z ∈ LinearMap.range a.toLinearMap := by
        intro z
        obtain ⟨y, hy⟩ := W₀.starProjection_apply_mem z
        exact ⟨y.val, hy⟩
      have hp (k : K) (z : H) : W₀.starProjection (σ k z) = σ k (W₀.starProjection z) := by
        apply W₀.eq_starProjection_of_mem_of_inner_eq_zero
          (W.apply_mem_toSubmodule k (W₀.starProjection_apply_mem z))
        intro y hy
        let I : H →ₗᵢ[ℂ] H := ⟨σ k, hu k⟩
        have hy' : σ k⁻¹ y ∈ W₀ := W.apply_mem_toSubmodule k⁻¹ hy
        have hy₁ : σ k (σ k⁻¹ y) = y := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        calc
          ⟪σ k z - σ k (W₀.starProjection z), y⟫_ℂ =
              ⟪I (z - W₀.starProjection z), I (σ k⁻¹ y)⟫_ℂ := by
            change _ = ⟪σ k (z - W₀.starProjection z), σ k (σ k⁻¹ y)⟫_ℂ
            rw [map_sub, hy₁]
          _ = ⟪z - W₀.starProjection z, σ k⁻¹ y⟫_ℂ := I.inner_map_map _ _
          _ = 0 := W₀.starProjection_inner_eq_zero _ _ hy'
      let e := LinearEquiv.ofInjective a.toLinearMap ha
      let P : S.toSubmodule →ₗ[ℂ] H :=
        W₀.starProjection.toLinearMap.comp S.toSubmodule.subtype
      let f₀ := e.symm.toLinearMap.comp (P.codRestrict _ fun z ↦ haW z)
      have hf (z : S.toSubmodule) : a (f₀ z) = W₀.starProjection (z : H) :=
        congrArg Subtype.val (e.apply_symm_apply ⟨P z, haW z⟩)
      let f : S.toRepresentation.IntertwiningMap ρ :=
        ⟨f₀, fun k ↦ LinearMap.ext fun z ↦ ha (by
          change a (f₀ (S.toRepresentation k z)) = a (ρ k (f₀ z))
          rw [a.isIntertwining, hf, hf]
          exact hp k z.val)⟩
      refine ⟨W₀.starProjection x, ⟨f ⊗ₜ[ℂ] (⟨x, hxS⟩ : S.toSubmodule), hf ⟨x, hxS⟩⟩, ?_⟩
      have hvW : a v ∈ W₀ := ⟨⟨v, hvD⟩, rfl⟩
      have hfix := W₀.starProjection_eq_self_iff.mpr hvW
      have hle := W₀ᗮ.norm_starProjection_apply_le (x - a v)
      rw [W₀.starProjection_orthogonal_val, map_sub, hfix, sub_sub_sub_cancel_right] at hle
      exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hle) hv)
    rw [hU.closure_eq] at hxU
    obtain ⟨t, ht⟩ := hxU
    exact ⟨multiplicityEvaluation S.toRepresentation ρ t, ht⟩

open WithConv TauCeti.Comodule RationalComodule

/-- A dense isometric realization of a rational coefficient has exactly the
prescribed compact-finite vectors, provided that rational intertwiners from
every finite-dimensional rational coefficient have finite multiplicity. -/
theorem range_eq_kFiniteVectors_of_dense_rational
    {C V K H : Type u} [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
    [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : TauCeti.Comodule ℂ C V) (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hm : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (d : TauCeti.Comodule ℂ C T), letI := d; letI := c
      Module.Finite ℂ (Hom ℂ C T V))
    {σ : Representation ℂ K H}
    (a : IntertwiningMap ((pointRepresentation c).comp ε) σ)
    (ha : Function.Injective a) (hd : DenseRange a) (hu : ∀ k x, ‖σ k x‖ = ‖x‖) :
    a.range = kFiniteVectors σ := by
  refine range_eq_kFiniteVectors_of_dense_admissible a ha hd hu ?_ ?_
  · intro v
    let := c
    obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
      (R := ℂ) (C := C) (M := V) v
    let : Module.Finite ℂ S := hS
    let j : IntertwiningMap ((pointRepresentation S.instComodule).comp ε)
        ((pointRepresentation c).comp ε) :=
      ⟨S.subtype.toLinearMap, fun k ↦ LinearMap.ext fun w ↦
        (atPoint_natural (ε k).ofConv S.subtype.toLinearMap S.subtype.map_coact w).symm⟩
    exact ⟨j.range, ⟨⟨v, hv⟩, rfl⟩, Module.Finite.range j.toLinearMap⟩
  · intro S hS
    let := hS
    exact finite_pointHom_of_rational_finiteMultiplicity c ε hε hm S.toSubmodule
      S.toRepresentation

end ClassicalFPP

