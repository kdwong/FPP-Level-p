import SharedGK.Modules.Basic
import AlgebraicFPP.TypeARootSum

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace DiagonalRepresentation
variable (M : DiagonalRepresentation C I)

def level (i : I) : ℝ := (M.e i C.positiveElement).re

theorem level_difference {α : C.h.root} {i j : I}
    (h : C.rootSystem.root α = M.e i - M.e j) :
    (α.val C.positiveElement).re = M.level i - M.level j :=
  congrArg Complex.re (LinearMap.congr_fun h C.positiveElement)

theorem level_injective : Function.Injective M.level := by
  intro i j e
  by_contra h
  obtain ⟨α,ha⟩ := M.differences i j h
  exact C.regular α ((M.level_difference ha).trans (sub_eq_zero.mpr e))

theorem simple_step (α : C.rootBase.support) {i j : I}
    (h : C.rootSystem.root α.val = M.e i - M.e j) :
    M.level j < M.level i ∧ ∀ k, M.level j < M.level k → M.level i ≤ M.level k := by
  have hp := (C.rootBase_isPos_iff _).mp
    (RootPairing.Base.isPos_of_mem_support α.property)
  rw [M.level_difference h] at hp
  refine ⟨sub_pos.mp hp,fun k hk ↦ ?_⟩
  by_contra! hi
  obtain ⟨β,hβ⟩ := M.differences i k (fun e ↦ hi.ne (congrArg M.level e.symm))
  obtain ⟨γ,hγ⟩ := M.differences k j (fun e ↦ hk.ne (congrArg M.level e.symm))
  have hb : C.rootBase.IsPos β := (C.rootBase_isPos_iff _).mpr (by
    rw [M.level_difference hβ]
    exact sub_pos.mpr hi)
  have hg : C.rootBase.IsPos γ := (C.rootBase_isPos_iff _).mpr (by
    rw [M.level_difference hγ]
    exact sub_pos.mpr hk)
  have he : C.rootSystem.root α.val = C.rootSystem.root β + C.rootSystem.root γ := by
    rw [h,hβ,hγ,sub_add_sub_cancel]
  have ht := C.rootBase.height_add he
  rw [RootPairing.Base.height_one_of_mem_support α.property] at ht
  have h₁ := C.rootBase.isPos_iff.mp hb
  have h₂ := C.rootBase.isPos_iff.mp hg
  omega

theorem simple_crosses (α β : C.rootBase.support) {i j k l : I}
    (ha : C.rootSystem.root α.val = M.e i - M.e j)
    (hb : C.rootSystem.root β.val = M.e k - M.e l) :
    M.level i ≤ M.level k ∧ M.level l < M.level i ↔ α = β := by
  obtain ⟨hij,si⟩ := M.simple_step α ha
  obtain ⟨hkl,sk⟩ := M.simple_step β hb
  have hu : Function.Injective C.rootSystem.root := C.rootSystem.root.injective
  constructor
  · rintro ⟨hik,hli⟩
    have e := M.level_injective (le_antisymm hik (sk i hli))
    subst k
    have f : j = l := by
      apply M.level_injective
      rcases lt_trichotomy (M.level j) (M.level l) with h|h|h
      · exact (hli.not_ge (si l h)).elim
      · exact h
      · exact (hij.not_ge (sk j h)).elim
    subst l
    exact Subtype.ext (hu (ha.trans hb.symm))
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := M.difference_unique i j k l
      (fun e ↦ hij.ne (congrArg M.level e.symm))
      (fun e ↦ hkl.ne (congrArg M.level e.symm)) (ha.symm.trans hb)
    exact ⟨le_rfl,hij⟩

end DiagonalRepresentation
end ClassicalFPP.SectionNine
