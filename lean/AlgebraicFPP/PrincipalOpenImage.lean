import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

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

open PrimeSpectrum

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]

private theorem generic_image [IsDomain B] (r : A →ₐ[ℂ] B) (hi : Function.Injective r) :
    ∃ a : A, a ≠ 0 ∧ ∀ p : PrimeSpectrum A, a ∉ p.asIdeal →
      ∃ q : PrimeSpectrum B, comap r.toRingHom q = p := by
  letI := Algebra.FiniteType.isNoetherianRing ℂ A
  have hf : r.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ A)
    rw [show r.toRingHom.comp (algebraMap ℂ A) = algebraMap ℂ B from
      RingHom.ext fun z ↦ r.commutes z]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨S,hS⟩ := exists_constructibleSetData_iff.mpr
    (isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.mp hf))
  let p₀ : PrimeSpectrum B := ⟨⊥,inferInstance⟩
  let p := comap r.toRingHom p₀
  have hp : p ∈ S.toSet := hS.symm ▸ (show p ∈ Set.range (comap r.toRingHom) from ⟨p₀,rfl⟩)
  simp only [ConstructibleSetData.toSet,Set.mem_iUnion,BasicConstructibleSetData.toSet,
    Set.mem_sdiff,mem_zeroLocus,Set.singleton_subset_iff] at hp
  obtain ⟨C,hC,hg,ha⟩ := hp
  refine ⟨C.f,fun e ↦ ha (e.symm ▸ p.asIdeal.zero_mem),?_⟩
  intro x hx
  change x ∈ Set.range (comap r.toRingHom)
  rw [← hS]
  simp only [ConstructibleSetData.toSet,Set.mem_iUnion,BasicConstructibleSetData.toSet,
    Set.mem_sdiff,mem_zeroLocus,Set.singleton_subset_iff]
  refine ⟨C,hC,?_,hx⟩
  intro y hy
  have he : r y = 0 := Ideal.mem_bot.mp (show r y ∈ (⊥ : Ideal B) from hg hy)
  rw [show y = 0 from hi (he.trans (map_zero r).symm)]
  exact x.asIdeal.zero_mem

/-- The image of a dominant map of irreducible affine varieties
contains a nonempty principal open subset, on complex points. -/
theorem principal_open_image [IsDomain B] (r : A →ₐ[ℂ] B) (hi : Function.Injective r) :
    ∃ a : A, a ≠ 0 ∧ ∀ p : A →ₐ[ℂ] ℂ, p a ≠ 0 →
      ∃ q : B →ₐ[ℂ] ℂ, q.comp r = p := by
  obtain ⟨a,ha,h⟩ := generic_image r hi
  refine ⟨a,ha,fun p hp ↦ ?_⟩
  let P : PrimeSpectrum A := comap p.toRingHom ⟨⊥,inferInstance⟩
  obtain ⟨Q,hQ⟩ := h P hp
  obtain ⟨m,hm,hQm⟩ := Q.asIdeal.exists_le_maximal Q.isPrime.ne_top
  letI := hm
  letI := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  let e : (B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let q := e.comp (Ideal.Quotient.mkₐ ℂ m)
  refine ⟨q,AlgHom.ext fun b ↦ ?_⟩
  have hb : b - algebraMap ℂ A (p b) ∈ P.asIdeal :=
    by
      change p (b - algebraMap ℂ A (p b)) = 0
      rw [map_sub,p.commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [← hQ] at hb
  have hz : (q.comp r) (b - algebraMap ℂ A (p b)) = 0 := by
    have h₀ : Ideal.Quotient.mk m (r (b - algebraMap ℂ A (p b))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hQm hb)
    exact (congrArg e h₀).trans (map_zero e)
  rw [map_sub,(q.comp r).commutes,Algebra.algebraMap_self_apply] at hz
  exact sub_eq_zero.mp hz

end CompactQuotient
end ABPTV
end ClassicalFPP
