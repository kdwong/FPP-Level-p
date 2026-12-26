import ClassicalFPP.CompactMultiplicity
import ClassicalFPP.LieCochainNaturality
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {A U S V N : Type*} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]

/-- A finite-dimensional family of tensors has its right coefficients in
one finite-dimensional rational subcomodule. -/
theorem exists_finite_subcomodule_tensor_range (c : TauCeti.Comodule ℂ A V)
    (f : U →ₗ[ℂ] S ⊗[ℂ] V) :
    let _ := c
    ∃ T : TauCeti.Subcomodule ℂ A V, Module.Finite ℂ T.toSubmodule ∧
      f.range ≤ LinearMap.range (T.toSubmodule.subtype.lTensor S) := by
  let _ := c
  let b := Module.finBasis ℂ U
  obtain ⟨W, hW, hw⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (Set.range (fun i ↦ f (b i))) (Set.finite_range _)
  let _ := hW
  let a := Module.finBasis ℂ W
  obtain ⟨T, hT, ht⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_of_setFinite
    (R := ℂ) (C := A) (Set.finite_range (fun j ↦ (a j : V)))
  have hWT : W ≤ T.toSubmodule := by
    intro v hv
    have hsum : v = ∑ j, a.repr (⟨v, hv⟩ : W) j • (a j : V) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        (congrArg W.subtype (a.sum_repr ⟨v, hv⟩)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (ht (Set.mem_range_self j))
  have hle : LinearMap.range (W.subtype.lTensor S) ≤
      LinearMap.range (T.toSubmodule.subtype.lTensor S) := by
    have he : W.subtype = T.toSubmodule.subtype.comp (Submodule.inclusion hWT) := rfl
    rw [he, LinearMap.lTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  refine ⟨T, hT, ?_⟩
  rintro _ ⟨u, rfl⟩
  have he : f u = ∑ i, b.repr u i • f (b i) := by
    simpa only [map_sum, map_smul] using (congrArg f (b.sum_repr u)).symm
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (hle (hw (Set.mem_range_self i)))

/-- A finite-dimensional family of alternating cochains with tensor
coefficients factors through a single finite-dimensional subcomodule
of the right coefficient. -/
theorem exists_finite_subcomodule_cochain_range (c : TauCeti.Comodule ℂ A V) (n : ℕ)
    (f : U →ₗ[ℂ] LieCochain.Cochain N (S ⊗[ℂ] V) n) :
    let _ := c
    ∃ T : TauCeti.Subcomodule ℂ A V, Module.Finite ℂ T.toSubmodule ∧ f.range ≤
      LinearMap.range ((T.toSubmodule.subtype.lTensor S).compAlternatingMapₗ ℂ) := by
  let _ := c
  let I := ⋀[ℂ]^n N
  let _ : FiniteDimensional ℂ I := Module.Finite.of_basis ((Module.finBasis ℂ N).exteriorPower n)
  let E : LieCochain.Cochain N (S ⊗[ℂ] V) n ≃ₗ[ℂ] (I →ₗ[ℂ] S ⊗[ℂ] V) :=
    exteriorPower.alternatingMapLinearEquiv
  let g := TensorProduct.lift (E.toLinearMap.comp f)
  obtain ⟨T, hT, ht⟩ := exists_finite_subcomodule_tensor_range c g
  let j := T.toSubmodule.subtype.lTensor S
  have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap
    (M := S) T.toSubmodule.subtype T.toSubmodule.subtype_injective
  let e := LinearEquiv.ofInjective j hj
  refine ⟨T, hT, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hu (v : Fin n → N) : f u v ∈ j.range := by
    have h : E (f u) (exteriorPower.ιMulti ℂ n v) ∈ j.range :=
      ht ⟨u ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ n v, rfl⟩
    rwa [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h
  let k := (f u).codRestrict j.range hu
  refine ⟨e.symm.toLinearMap.compAlternatingMap k, ?_⟩
  apply AlternatingMap.ext
  intro v
  exact congrArg Subtype.val (e.apply_symm_apply (k v))

end ClassicalFPP.RationalComodule
