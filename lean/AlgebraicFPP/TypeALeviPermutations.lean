import SharedGK.Modules.Basic
import AlgebraicFPP.TypeARealParameters

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

/-- A diagonal spectrum, unordered within each equal-grade block. -/
def HasBlockSpectrum (grade v : I → ℝ) (ξ : Module.Dual ℂ C.h) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i, grade (σ i) = grade i) ∧
    M.IsDiagonalParameter ξ (v ∘ σ.symm)

theorem diagonal_reflection (α : C.h.root) (i j : I) (hij : i ≠ j)
    (hα : C.rootSystem.root α = M.e i - M.e j) (k : I) :
    C.rootSystem.reflection α (M.e k) = M.e (Equiv.swap i j k) := by
  rw [C.rootSystem.reflection_apply,M.coroot α i j hij hα k,hα]
  by_cases hi : k = i
  · subst k
    simp [hij]
  by_cases hj : k = j
  · subst k
    simp [hij.symm]
  rw [if_neg hi,if_neg hj,sub_zero,zero_smul,sub_zero,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem diagonal_reflect_parameter (α : C.h.root) (i j : I) (hij : i ≠ j)
    (hα : C.rootSystem.root α = M.e i - M.e j)
    {v : I → ℝ} {ξ : Module.Dual ℂ C.h} (h : M.IsDiagonalParameter ξ v) :
    M.IsDiagonalParameter (C.rootSystem.reflection α ξ) (v ∘ Equiv.swap i j) := by
  intro β a b hab he
  have e : C.rootSystem.coroot' (C.rootSystem.reflectionPerm α β) ξ =
      C.rootSystem.coroot' β (C.rootSystem.reflection α ξ) := by
    rw [C.rootSystem.coroot'_reflectionPerm]
    rfl
  rw [← e]
  refine h _ _ _ ((Equiv.swap i j).injective.ne hab) ?_
  rw [C.rootSystem.root_reflectionPerm,he,map_sub,M.diagonal_reflection α i j hij hα,
    M.diagonal_reflection α i j hij hα]

theorem block_reflection {grade v : I → ℝ} {ξ : Module.Dual ℂ C.h}
    (α : C.h.root) (i j : I) (hij : i ≠ j)
    (hα : C.rootSystem.root α = M.e i - M.e j) (hg : grade i = grade j)
    (h : M.HasBlockSpectrum grade v ξ) :
    M.HasBlockSpectrum grade v (C.rootSystem.reflection α ξ) := by
  obtain ⟨σ,hs,hv⟩ := h
  have eg (k) : grade (Equiv.swap i j k) = grade k := by
    by_cases hi : k = i
    · subst k
      rw [Equiv.swap_apply_left,hg]
    by_cases hj : k = j
    · subst k
      rw [Equiv.swap_apply_right,hg]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  refine ⟨σ.trans (Equiv.swap i j), fun k ↦ (eg _).trans (hs k),?_⟩
  rw [Equiv.symm_trans,Equiv.symm_swap]
  exact M.diagonal_reflect_parameter α i j hij hα hv

end DiagonalRepresentation
end ClassicalFPP.SectionNine
