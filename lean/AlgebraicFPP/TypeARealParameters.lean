import AlgebraicFPP.TypeACoroot
import ClassicalFPP.DominantCharacter

/-! Real diagonal coordinates of a type A parameter. No preferred
representative of its class modulo constant vectors is required. -/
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

open private ClassicalFPP.pairing_weyl from ClassicalFPP.DominantCharacter

theorem complex_coordinates (ξ : Module.Dual ℂ C.h) :
    ∃ v : I → ℂ, ∀ α i j, i ≠ j → C.rootSystem.root α = M.e i - M.e j →
      C.rootSystem.coroot' α ξ = v i - v j := by
  have hs : ξ ∈ Submodule.span ℂ (Set.range C.rootSystem.root) := by simp
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β,rfl⟩ := hx
    obtain ⟨l,m,_,hβ⟩ := M.roots β
    refine ⟨fun i ↦ (if l = i then 1 else 0) - (if m = i then 1 else 0), ?_⟩
    intro α i j hij hr
    rw [hβ,map_sub,M.coroot α i j hij hr,M.coroot α i j hij hr]
    exact sub_sub_sub_comm _ _ _ _
  | zero =>
    exact ⟨0,fun α i j _ _ ↦ by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨v,hv⟩ := ihx
    obtain ⟨w,hw⟩ := ihy
    refine ⟨v+w, ?_⟩
    intro α i j hij hr
    rw [map_add,hv α i j hij hr,hw α i j hij hr,Pi.add_apply,Pi.add_apply]
    abel
  | smul c x hx ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨c • v, ?_⟩
    intro α i j hij hr
    rw [map_smul,hv α i j hij hr,Pi.smul_apply,Pi.smul_apply,smul_sub]

/-- Every coroot takes a real value on every representative of a real
infinitesimal character, including singular representatives. -/
theorem real_coroot (ξ : Module.Dual ℂ C.h) (Λ : C.DominantRealParameter)
    (hc : C.centralCharacter ξ = Λ.centralCharacter) (α : C.h.root) :
    (C.rootSystem.coroot' α ξ).im = 0 := by
  obtain ⟨w,hw⟩ := (C.centralCharacter_eq_iff ξ Λ.val.val).mp hc
  obtain ⟨β,rfl⟩ := (C.rootSystem.weylGroupToPerm w).surjective α
  have he : C.rootSystem.coroot' β Λ.val.val = (Λ.pairCoroot β : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
    exact (C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ Λ.val
      (C.realRootSystem.coroot β)).symm
  rw [hw,ClassicalFPP.pairing_weyl,he,Complex.ofReal_im]

def IsDiagonalParameter (ξ : Module.Dual ℂ C.h) (v : I → ℝ) : Prop :=
  ∀ α i j, i ≠ j → C.rootSystem.root α = M.e i - M.e j →
    C.rootSystem.coroot' α ξ = (v i : ℂ) - v j

theorem real_coordinates (ξ : Module.Dual ℂ C.h) (Λ : C.DominantRealParameter)
    (hc : C.centralCharacter ξ = Λ.centralCharacter) :
    ∃ v, M.IsDiagonalParameter ξ v := by
  obtain ⟨v,hv⟩ := M.complex_coordinates ξ
  refine ⟨fun i ↦ (v i).re, ?_⟩
  intro α i j hij hr
  apply Complex.ext
  · rw [hv α i j hij hr,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  · rw [real_coroot ξ Λ hc,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_im,sub_zero]

theorem diagonal_difference {ξ : Module.Dual ℂ C.h} {v w : I → ℝ}
    (hv : M.IsDiagonalParameter ξ v) (hw : M.IsDiagonalParameter ξ w) (i j : I) :
    v i - v j = w i - w j := by
  by_cases hij : i = j
  · simp [hij]
  obtain ⟨α,hα⟩ := M.differences i j hij
  exact_mod_cast (hv α i j hij hα).symm.trans (hw α i j hij hα)

end DiagonalRepresentation
end ClassicalFPP.SectionNine
