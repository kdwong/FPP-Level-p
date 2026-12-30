import SharedGK.Modules.Basic
import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.PairedRowCoroots

/-! Central characters under reflections in the coordinate differences and sums of type D. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "R" => C.rootSystem
local notation "W" => C.rootSystem.weylGroup
local notation "E" w:arg => RootPairing.Equiv.weightEquiv C.rootSystem C.rootSystem (Subtype.val (w : W))

open SectionSix Module
variable {I : Type*} [Fintype I] [DecidableEq I] (e : Basis I ℂ (Module.Dual ℂ C.h))
  (he : Set.range C.rootSystem.root = compactRowCoordinateRoots (Fin 0) e)
local notation "χ" => C.centralCharacter

theorem central_reflection (α : C.h.root) (ν : Module.Dual ℂ C.h) :
    (χ) ν = (χ) ((R).reflection α ν) := by
  symm
  apply (C.centralCharacter_eq_iff _ _).mpr
  refine ⟨RootPairing.weylGroup.ofIdx (R) α,?_⟩
  change (R).reflection α ν = RootPairing.weylGroup.ofIdx (R) α • ν
  rw [RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul]

include he in
theorem central_swap (i j : I) (hij : i ≠ j) (ν : Module.Dual ℂ C.h) :
    ∃ μ, (χ) ν = (χ) μ ∧ ∀ k, e.repr μ k = e.repr ν (Equiv.swap i j k) := by
  have h : e i - e j ∈ Set.range (R).root := by
    rw [he]
    exact ⟨sub_ne_zero.mpr (e.injective.ne hij),Or.inr ⟨i,j,hij,Or.inl rfl⟩⟩
  obtain ⟨α,hα⟩ := h
  refine ⟨_,C.central_reflection α ν,?_⟩
  intro k
  rw [(R).reflection_apply,complex_orthogonal_difference_corootFunctional (R) (Fin 0)
    e he α i j hij hα,hα]
  simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,LinearMap.sub_apply,
    Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  by_cases hi : k = i
  · subst k
    simp [hij,hij.symm]
    <;> ring
  by_cases hj : k = j
  · subst k
    simp [hij,hij.symm]
    <;> ring
  simp [hi,hj,Ne.symm hi,Ne.symm hj,Equiv.swap_apply_of_ne_of_ne hi hj]

include he in
theorem central_signed_swap (i j : I) (hij : i ≠ j) (ν : Module.Dual ℂ C.h) :
    ∃ μ, (χ) ν = (χ) μ ∧ ∀ k, e.repr μ k =
      if k = i then -e.repr ν j else if k = j then -e.repr ν i else e.repr ν k := by
  have h : e i + e j ∈ Set.range (R).root := by
    rw [he]
    refine ⟨?_,Or.inr ⟨i,j,hij,Or.inr (Or.inl rfl)⟩⟩
    intro hz
    have hh := congrArg (fun u ↦ e.repr u i) hz
    simp [hij] at hh
  obtain ⟨α,hα⟩ := h
  refine ⟨_,C.central_reflection α ν,?_⟩
  intro k
  rw [(R).reflection_apply,complex_orthogonal_sum_corootFunctional (R) (Fin 0)
    e he α i j hij hα,hα]
  simp only [map_sub,map_smul,map_add,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.add_apply,
    LinearMap.add_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  by_cases hi : k = i
  · subst k
    simp [hij,hij.symm]
    <;> ring
  by_cases hj : k = j
  · subst k
    simp [hij,hij.symm]
    <;> ring
  simp [hi,hj,Ne.symm hi,Ne.symm hj]

include he in
theorem central_permutation (σ : Equiv.Perm I) (ν μ : Module.Dual ℂ C.h)
    (h : ∀ k, e.repr μ k = e.repr ν (σ k)) : (χ) ν = (χ) μ := by
  induction σ using Equiv.Perm.swap_induction_on generalizing ν with
  | one =>
    exact congrArg (χ) (e.repr.injective (Finsupp.ext fun k ↦ (h k).symm))
  | swap_mul σ i j hij ih =>
    obtain ⟨ψ,hψ,hk⟩ := C.central_swap e he i j hij ν
    exact hψ.trans (ih ψ fun k ↦ (h k).trans (hk (σ k)).symm)

end ClassicalFPP.PositiveCartan
