import SharedGK.Modules.Basic
import AlgebraicFPP.SphereGraph

/-! Action of the Cartan involution on the generating equations. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


open Module

variable {g W ι : Type} [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
    [Fintype ι]

local notation "dimK" => (Fintype.card ι : ℂ)

private theorem span_of_signed {U : Type} [AddCommGroup U] [Module ℂ U]
    {S T : Set U}
    (hf : ∀ x ∈ S, x ∈ T ∨ -x ∈ T) (hb : ∀ x ∈ T, x ∈ S ∨ -x ∈ S) :
    Submodule.span ℂ S = Submodule.span ℂ T := by
  have h {M N : Set U} (e : ∀ x ∈ M, x ∈ N ∨ -x ∈ N) :
      Submodule.span ℂ M ≤ Submodule.span ℂ N := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases e x hx with hn | hn
    · exact Submodule.subset_span hn
    · exact (Submodule.neg_mem_iff _).mp (Submodule.subset_span hn)
  exact le_antisymm (h hf) (h hb)

/-- Transport the generating equations, with simultaneous change of
the sign of the parameter and of the chosen restricted root. -/
theorem span_adjoin_image (θ : g →ₗ[ℂ] g) (F : OrthogonalFrame ι g)
    (hX : ∀ i, θ (F.X i) = - F.X i) (hJ : ∀ i j, θ (F.J i j) = F.J i j)
    (C : Set (g × End ℂ W)) (R : ι → ι → End ℂ W) (t b : ℂ) :
    Submodule.span ℂ ((fun z ↦ (θ z.1,z.2)) '' adjoin C F R t b) =
      Submodule.span ℂ (adjoin ((fun z ↦ (θ z.1,z.2)) '' C) F R (-t) (-b)) := by
  let p : g × End ℂ W → g × End ℂ W := fun z ↦ (θ z.1,z.2)
  let H (t b : ℂ) : g × End ℂ W := (F.X none, ((t+b*dimK)/2) • LinearMap.id)
  let N (i : ι) (b : ℂ) : g × End ℂ W := (F.X (some i) - b • F.J none (some i),0)
  have hh : p (H t b) = -H (-t) (-b) := by
    have e : (-t + -b*dimK)/2 = -((t + b*dimK)/2) := by ring
    apply Prod.ext
    · exact hX none
    change ((t+b*dimK)/2) • LinearMap.id = -(((-t + -b*dimK)/2) • LinearMap.id)
    rw [e, neg_smul, neg_neg]
  have hn (i : ι) : p (N i b) = -N i (-b) := by
    apply Prod.ext
    · dsimp [p,N]
      rw [map_sub,map_smul,hX,hJ,neg_smul]
      abel
    · exact (neg_zero : -(0 : End ℂ W) = 0).symm
  apply span_of_signed
  · rintro _ ⟨z,hz,rfl⟩
    change p z ∈ _ ∨ -p z ∈ _
    rcases hz with hz | rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · exact Or.inl (Or.inl ⟨_,hz,rfl⟩)
    · right
      exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mpr hh))
    · right
      exact Or.inr (Or.inr (Or.inl ⟨i,neg_eq_iff_eq_neg.mpr (hn i)⟩))
    · left
      exact Or.inr (Or.inr (Or.inr ⟨i,j,Prod.ext (hJ _ _) rfl⟩))
  · intro z hz
    rcases hz with ⟨x,hx,rfl⟩ | rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · exact Or.inl ⟨x, Or.inl hx,rfl⟩
    · exact Or.inr ⟨H t b,Or.inr (Or.inl rfl),hh⟩
    · exact Or.inr ⟨N i b,Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)),hn i⟩
    · exact Or.inl ⟨_,Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩)),Prod.ext (hJ _ _) rfl⟩

theorem span_adjoin_opposite (θ : g →ₗ[ℂ] g) (F : OrthogonalFrame ι g)
    (hX : ∀ i, θ (F.X i) = -F.X i) (hJ : ∀ i j, θ (F.J i j) = F.J i j)
    (S : Set (g × End ℂ W)) (R : ι → ι → End ℂ W) (t : ℂ)
    (hs : Submodule.span ℂ S = Submodule.span ℂ (adjoin ∅ F R (-t) 1)) :
    Submodule.span ℂ ((fun z ↦ (θ z.1,z.2)) '' S) =
      Submodule.span ℂ (adjoin ∅ F R t (-1)) := by
  let p := θ.prodMap (LinearMap.id : End ℂ (End ℂ W))
  have he := congrArg (Submodule.map p) hs
  rw [Submodule.map_span,Submodule.map_span] at he
  have h := span_adjoin_image θ F hX hJ ∅ R (-t) 1
  rw [Set.image_empty,neg_neg] at h
  exact he.trans h

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
