import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityOperators

/-! The tensor action on the group of pairs with equal determinant. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


attribute [local instance 100] LieRing.ofAssociativeRing
variable {K H g l : Type} [Group K] [Group H] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {π : g →ₗ⁅ℂ⁆ End ℂ V} {δ : l →ₗ⁅ℂ⁆ End ℂ Y}
    {Γ : Set (ℤˣ × End ℂ W)}


variable {T : Orientation χ ρ} {U : Orientation ψ σ}
    {S : Submodule ℂ (V ⊗[ℂ] W)} {B : Submodule ℂ (Y ⊗[ℂ] W)}
variable {F C m : Type} [AddCommGroup F] [Module ℂ F]
    [Group C] [LieRing m] [LieAlgebra ℂ m] {τ : Representation ℂ C F}
    {d : m →ₗ⁅ℂ⁆ End ℂ F} {i : F →ₗ[ℂ] V ⊗[ℂ] W}


variable {β : Representation ℂ H W} {ω : l →ₗ⁅ℂ⁆ End ℂ W}

def residual (ψ : H →* ℤˣ) (β : Representation ℂ H W) (ω : l →ₗ⁅ℂ⁆ End ℂ W) :
    Set (ℤˣ × End ℂ W) :=
  {a | (∃ h, a.1 = ψ h ∧ a.2 = β h) ∨ (a.1 = 1 ∧ ∃ y, a.2 = ω y)}

/-- An arbitrary central cover is permitted. The images of its two
actions determine the subspaces under consideration. -/
structure Paired (i : F →ₗ[ℂ] V ⊗[ℂ] W) (τ : Representation ℂ C F)
    (d : m →ₗ⁅ℂ⁆ End ℂ F) (χ : K →* ℤˣ) (ρ : Representation ℂ K V)
    (π : g →ₗ⁅ℂ⁆ End ℂ V) (ψ : H →* ℤˣ) (β : Representation ℂ H W)
    (ω : l →ₗ⁅ℂ⁆ End ℂ W) : Prop where
  compact : ∀ k h, χ k = ψ h → ∃ c, ∀ v, i (τ c v) = TensorProduct.map (ρ k) (β h) (i v)
  lie : ∀ x y, ∃ z, ∀ v, i (d z v) = (π x).rTensor W (i v) + (ω y).lTensor V (i v)
  compact' : ∀ c, ∃ k h, χ k = ψ h ∧ ∀ v, i (τ c v) = TensorProduct.map (ρ k) (β h) (i v)
  lie' : ∀ z, ∃ x y, ∀ v, i (d z v) = (π x).rTensor W (i v) + (ω y).lTensor V (i v)

variable (E : Paired i τ d χ ρ π ψ β ω)
include E

theorem Paired.lifts : Lifts i τ d (operations χ ρ π (residual ψ β ω)) := by
  have hc (c : C) : τ c ∈ jointActionAlgebra τ d :=
    Algebra.subset_adjoin (.inl ⟨c,rfl⟩)
  have hl (z : m) : d z ∈ jointActionAlgebra τ d :=
    Algebra.subset_adjoin (.inr ⟨z,rfl⟩)
  rintro _ (⟨k,hk,rfl⟩ | ⟨x,rfl⟩ | ⟨k,a,ha,rfl⟩)
  · obtain ⟨c,he⟩ := E.compact k 1 (hk.trans (map_one ψ).symm)
    refine ⟨_,hc c, fun v ↦ ?_⟩
    rw [he,map_one]
    rfl
  · obtain ⟨z,he⟩ := E.lie x 0
    refine ⟨_,hl z, fun v ↦ ?_⟩
    rw [he,map_zero,LinearMap.lTensor_zero,LinearMap.zero_apply,add_zero]
  change (∃ h, χ k = ψ h ∧ a = β h) ∨ (χ k = 1 ∧ ∃ y, a = ω y) at ha
  rcases ha with ⟨h,hk,rfl⟩|⟨hk,y,rfl⟩
  · obtain ⟨c,he⟩ := E.compact k h hk
    exact ⟨_,hc c,fun v ↦ (he v).symm⟩
  obtain ⟨c,he⟩ := E.compact k 1 (hk.trans (map_one ψ).symm)
  obtain ⟨z,hz⟩ := E.lie 0 y
  refine ⟨_,(jointActionAlgebra τ d).mul_mem (hc c) (hl z),fun v ↦ ?_⟩
  rw [End.mul_apply,he,hz,map_zero,LinearMap.rTensor_zero,LinearMap.zero_apply,zero_add,map_one]
  change _ = (ρ k).rTensor W ((ω y).lTensor V (i v))
  have eq : TensorProduct.map (ρ k) (ω y) = ((ρ k).rTensor W).comp ((ω y).lTensor V) := by
    apply TensorProduct.ext'
    intro u w
    simp only [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul]
  exact LinearMap.congr_fun eq _

theorem Paired.descends : Descends i τ d (operations χ ρ π (residual ψ β ω)) := by
  rintro _ (⟨c,rfl⟩|⟨z,rfl⟩)
  · obtain ⟨k,h,hk,he⟩ := E.compact' c
    exact ⟨_,Algebra.subset_adjoin (.inr (.inr ⟨k,β h,.inl ⟨h,hk,rfl⟩,rfl⟩)),he⟩
  obtain ⟨x,y,hy⟩ := E.lie' z
  have h : (ω y).lTensor V ∈ operations χ ρ π (residual ψ β ω) := by
    refine .inr (.inr ⟨1,ω y,.inr ⟨map_one χ,y,rfl⟩,?_⟩)
    rw [map_one]
    rfl
  refine ⟨(π x).rTensor W + (ω y).lTensor V,add_mem
    (Algebra.subset_adjoin (.inr (.inl ⟨x,rfl⟩))) (Algebra.subset_adjoin h),hy⟩

#print axioms Paired.lifts
#print axioms Paired.descends
end ClassicalFPP.SectionSeven.ParityTensor
