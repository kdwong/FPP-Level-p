import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixComplexCoroots
import AlgebraicFPP.IntegralOrthogonalAxes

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

include hr ha in
/-- Twice each coordinate axis is integral, including the short
rank-one system. In rank one the spanning property forces a short
root. -/
theorem integral_orthogonal_twice (i : I) :
    IntegralAxis C.h C.positiveElement ((2 : ℂ) • a i) := by
  cases subsingleton_or_nontrivial I with
  | inr h =>
    letI := h
    exact integral_orthogonal_double C E b hr a ha i
  | inl h =>
    have he : Nonempty E := by
      by_contra hn
      have h₀ : Set.range C.rootSystem.root = ∅ := by
        rw [hr]
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro μ ⟨_, ⟨hE,_⟩ | ⟨i,j,hij,_⟩⟩
        · exact hn hE
        · exact hij (h.elim i j)
      have hu : b i ∈ Submodule.span ℂ (Set.range C.rootSystem.root) := by
        rw [RootPairing.IsRootSystem.span_root_eq_top]
        exact Submodule.mem_top
      rw [h₀,Submodule.span_empty,Submodule.mem_bot] at hu
      exact b.ne_zero i hu
    have ht : b i ∈ Set.range C.rootSystem.root := by
      rw [hr]
      exact ⟨b.ne_zero _,Or.inl ⟨he,i,Or.inl rfl⟩⟩
    obtain ⟨α,hα⟩ := ht
    intro μ hμ
    obtain ⟨z,hz⟩ := IntegralAxis.of_root C.h C.positiveElement C.regular α μ hμ
    refine ⟨z,?_⟩
    change C.rootSystem.coroot' α μ = _ at hz
    rw [complex_orthogonal_short_corootFunctional C.rootSystem E b hr α i hα,
      two_smul,LinearMap.add_apply,dual_axis C b a ha] at hz
    rw [two_smul,map_add,hz]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
