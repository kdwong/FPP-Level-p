import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParityOperators

/-! Simplicity on the determinant subgroup. -/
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

theorem Descends.simple_range (hl : Descends i τ d (operations χ ρ π Γ))
    (hi : Function.Injective i) (hf : JointlyIrreducible τ d)
    (hs : Stable χ ρ π Γ i.range) :
    SimplePart χ ρ π Γ i.range := by
  let _ : Nontrivial F := hf.1
  obtain ⟨v,hv⟩ := exists_ne (0 : F)
  refine ⟨?_,hs,?_⟩
  · intro he
    have hmem : i v ∈ i.range := ⟨v,rfl⟩
    rw [he,Submodule.mem_bot] at hmem
    exact hv (hi (by rw [map_zero,hmem]))
  intro D hD hd
  have h := hl.stable_comap hd
  let A : Subrepresentation τ :=
    ⟨D.comap i,fun k ↦ h _ (.inl ⟨k,rfl⟩)⟩
  have he : A.toSubmodule.map i = D := by
    change (D.comap i).map i = D
    rw [Submodule.map_comap_eq,inf_eq_right.mpr hD]
  rcases hf.2 A (fun X ↦ h _ (.inr ⟨X,rfl⟩)) with h₀|h₁
  · left
    rw [← he,h₀]
    exact Submodule.map_bot i
  right
  rw [← he,h₁]
  exact Submodule.map_top i

theorem Lifts.simple (hl : Lifts i τ d (operations χ ρ π Γ))
    (hi : Function.Injective i) (hs : SimplePart χ ρ π Γ i.range) :
    JointlyIrreducible τ d := by
  obtain ⟨x,⟨v,rfl⟩,hv⟩ := i.range.ne_bot_iff.mp hs.1
  refine ⟨⟨v,0,fun e ↦ hv (by rw [e,map_zero])⟩,?_⟩
  intro D hd
  rcases hs.2.2 _ (show D.toSubmodule.map i ≤ i.range by rintro _ ⟨w,_,rfl⟩; exact ⟨w,rfl⟩)
      (hl.stable_map D hd) with h₀|h₁
  · left
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.map_injective_of_injective hi
    exact h₀.trans (Submodule.map_bot i).symm
  right
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective hi
  exact h₁.trans (Submodule.map_top i).symm

end ClassicalFPP.SectionSeven.ParityTensor

namespace ClassicalFPP.SectionSeven
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g A : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [CommRing A] [HopfAlgebra ℂ A]
    {P : GKCoordinates A g} [P.Presentation]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (X : Representations.{0} P)

include hk in
theorem joint_of_irreducible (h : X.IsIrreducible) :
    JointlyIrreducible ((pointRepresentation X.coaction).comp κ) X.action := by
  let _ := X.coaction
  refine ⟨h.1,?_⟩
  intro S hS
  let E := restrictionSubrepresentationOrderIso κ hk X.coaction
  rcases h.2 (E.symm S) hS with he|he
  · exact .inl (E.symm.injective (he.trans E.symm.map_bot.symm))
  exact .inr (E.symm.injective (he.trans E.symm.map_top.symm))

include hk in
theorem irreducible_of_joint (h : JointlyIrreducible ((pointRepresentation X.coaction).comp κ)
    X.action) : X.IsIrreducible := by
  let _ := X.coaction
  refine ⟨h.1,?_⟩
  intro S hS
  let E := restrictionSubrepresentationOrderIso κ hk X.coaction
  rcases h.2 (E S) hS with he|he
  · exact .inl (E.injective (he.trans E.map_bot.symm))
  exact .inr (E.injective (he.trans E.map_top.symm))

#print axioms irreducible_of_joint
end ClassicalFPP.SectionSeven
