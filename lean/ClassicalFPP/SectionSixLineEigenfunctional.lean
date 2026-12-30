import ClassicalFPP.SectionSixDominantCharacter

/-! A one-dimensional inducing module has a nonzero eigenfunctional.
The weight is real whenever it gives the infinitesimal character of a
nonzero constituent with real infinitesimal character. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Module

theorem line_eigenfunctional {l V : Type} [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V] (ρ : l →ₗ⁅ℂ⁆ End ℂ V)
    (hd : finrank ℂ V = 1) :
    ∃ (η : l →ₗ⁅ℂ⁆ ℂ) (f : Dual ℂ V), f ≠ 0 ∧ ∀ x v, f (ρ x v) = η x * f v := by
  letI : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  let e := LinearEquiv.ofFinrankEq V ℂ (hd.trans (Module.finrank_self ℂ).symm)
  let u := e.symm 1
  have hu : e u = 1 := e.apply_symm_apply _
  let η : Dual ℂ l :=
    { toFun := fun x ↦ e (ρ x u)
      map_add' := by intro x y; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by intro a x; simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  have hη (x : l) (v : V) : e (ρ x v) = η x * e v := by
    have hv : e v • u = v := e.injective (by rw [map_smul,smul_eq_mul,hu,mul_one])
    change e (ρ x v) = e (ρ x u) * e v
    conv => lhs; rw [← hv]
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  have hb (x y : l) : η ⁅x,y⁆ = ⁅η x,η y⁆ := by
    change e (ρ ⁅x,y⁆ u) = _
    rw [ρ.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      map_sub,hη,hη,hη,hη,hu,mul_one,mul_one,Ring.lie_def]
  refine ⟨⟨η,by intro x y; exact hb x y⟩,e.toLinearMap,?_,hη⟩
  intro hz
  exact one_ne_zero (hu.symm.trans (congrArg (fun f : Dual ℂ V ↦ f u) hz))

theorem real_weight_of_subquotient_character {g V : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (C : PositiveCartan g)
    (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (ξ₀ : Dual ℂ C.h)
    (hr : C.HasRealInfinitesimalCharacter ρ)
    (hχ : HasInfinitesimalCharacter ρ (C.centralCharacter ξ₀)) :
    ξ₀ ∈ C.rootSystem.rootSpan ℝ := by
  obtain ⟨Λ,hΛ⟩ := hr
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have h : C.centralCharacter ξ₀ = C.centralCharacter Λ.val.val := by
    ext z
    exact smul_left_injective ℂ hv ((hχ z v).symm.trans (hΛ z v))
  obtain ⟨w,hw⟩ := (C.centralCharacter_eq_iff _ _).mp h
  let l := (w.val.weightEquiv C.rootSystem C.rootSystem).toLinearMap.restrictScalars ℝ
  have hl : C.rootSystem.rootSpan ℝ ≤ (C.rootSystem.rootSpan ℝ).comap l := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change w • C.rootSystem.root i ∈ C.rootSystem.rootSpan ℝ
    rw [C.rootSystem.weylGroup_apply_root]
    exact Submodule.subset_span ⟨_,rfl⟩
  rw [hw]
  exact hl Λ.val.property

end ClassicalFPP.SectionSix
