import SharedGK.Modules.Basic
import ClassicalFPP.PairedRowCoroots
import AlgebraicFPP.IntegralCorootAxis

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
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule

open SectionSix Module
variable {I L : Type} [Fintype I] [DecidableEq I]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (C : PositiveCartan L) (E : Type) (b : Basis I ℂ (Dual ℂ C.h))
  (hr : Set.range C.rootSystem.root = compactRowCoordinateRoots E b)
  (a : I → C.h) (ha : ∀ i j, b i (a j) = if j = i then 1 else 0)

include ha in
theorem dual_axis (i : I) (μ : Dual ℂ C.h) : b.coord i μ = μ (a i) := by
  have e : b.coord i = Dual.eval ℂ C.h (a i) := by
    apply b.ext
    intro j
    change b.coord i (b j) = b j (a i)
    rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ha]
    simp [eq_comm]
  exact LinearMap.congr_fun e μ

include hr ha in
theorem integral_orthogonal_pair {i j : I} (hij : i ≠ j) :
    IntegralAxis C.h C.positiveElement (a i - a j) ∧
    IntegralAxis C.h C.positiveElement (a i + a j) := by
  have hm : b i - b j ≠ 0 := sub_ne_zero.mpr (b.injective.ne hij)
  have hp : b i + b j ≠ 0 := by
    intro h
    have z := LinearMap.congr_fun h (a i)
    simp [ha,hij] at z
  have h₁ : b i - b j ∈ Set.range C.rootSystem.root := by
    rw [hr]
    exact ⟨hm,Or.inr ⟨i,j,hij,Or.inl rfl⟩⟩
  have h₂ : b i + b j ∈ Set.range C.rootSystem.root := by
    rw [hr]
    exact ⟨hp,Or.inr ⟨i,j,hij,Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨α,hα⟩ := h₁
  obtain ⟨β,hβ⟩ := h₂
  constructor
  · intro μ hμ
    obtain ⟨z,hz⟩ := IntegralAxis.of_root C.h C.positiveElement C.regular α μ hμ
    refine ⟨z,?_⟩
    change C.rootSystem.coroot' α μ = _ at hz
    rw [complex_orthogonal_difference_corootFunctional C.rootSystem E b hr α i j hij hα,
      LinearMap.sub_apply,dual_axis C b a ha,dual_axis C b a ha] at hz
    rw [map_sub,hz]
  · intro μ hμ
    obtain ⟨z,hz⟩ := IntegralAxis.of_root C.h C.positiveElement C.regular β μ hμ
    refine ⟨z,?_⟩
    change C.rootSystem.coroot' β μ = _ at hz
    rw [complex_orthogonal_sum_corootFunctional C.rootSystem E b hr β i j hij hβ,
      LinearMap.add_apply,dual_axis C b a ha,dual_axis C b a ha] at hz
    rw [map_add,hz]

include hr ha in
theorem integral_orthogonal_double [Nontrivial I] (i : I) :
    IntegralAxis C.h C.positiveElement ((2 : ℂ) • a i) := by
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨hm,hp⟩ := integral_orthogonal_pair C E b hr a ha hji.symm
  have he : (2 : ℂ) • a i = (a i - a j) + (a i + a j) := by
    rw [two_smul]
    abel
  rw [he]
  exact hm.add hp

end InvariantDifferentials
end ABPTV
end ClassicalFPP
