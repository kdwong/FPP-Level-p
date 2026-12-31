import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherDegrees
import AlgebraicFPP.PlaneParityCriterion

/-! The unchanged factors of the inducing Levi. Simultaneous reversals
of their orientations are allowed. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneRotation
variable {ι : Type} (D : Representations.{0} L₀) (𝔰 : Submodule ℂ m) (R : ι → m)

/-- The subspace of the Levi spanned by the remaining factors, and the
circle generators in those factors. -/
structure SeparatePlanes (L₀ : GKCoordinates B m) (𝔰 : Submodule ℂ m) (R : ι → m) : Prop where
  member : ∀ i, R i ∈ 𝔰
  separate : ∀ X : m, ∃ Y ∈ 𝔰, ∃ Z, X = Y + Z ∧ ∀ U ∈ 𝔰, ⁅U,Z⁆ = 0
  signs : ∀ k : B →ₐ[ℂ] ℂ, ∃ a : ι → ℤˣ, ∀ i,
    atPoint k L₀.adjoint (R i) = ((a i).val:ℂ) • R i
  normal : ∀ k : B →ₐ[ℂ] ℂ, ∀ X ∈ 𝔰, ∃ Y ∈ 𝔰, atPoint k L₀.adjoint Y = X

theorem total_of_irreducible (hD : D.IsIrreducible) (h : SeparatePlanes (L₀ := L₀) 𝔰 R) :
    Total (fun i ↦ D.action (R i)) (D.action '' (𝔰 : Set m)) := by
  intro L h₁ h₂ hn
  have hI := joint_of_irreducible (MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ)))
    (fun a b hab ↦ hM.separates a b (fun k ↦ hab (WithConv.toConv k))) D hD
  let τ := (pointRepresentation D.coaction).comp (MonoidHom.id (WithConv (B →ₐ[ℂ] ℂ)))
  have hk (k : WithConv (B →ₐ[ℂ] ℂ)) :
      Moves (fun i ↦ D.action (R i)) (D.action '' (𝔰 : Set m)) (τ k) := by
    constructor
    · obtain ⟨a,ha⟩ := h.signs k.ofConv
      refine ⟨a,fun i w ↦ ?_⟩
      have he := D.atPoint_action k.ofConv (R i) w
      rw [ha,map_smul,LinearMap.smul_apply] at he
      exact he
    · rintro _ ⟨X,hX,rfl⟩
      obtain ⟨Y,hY,he⟩ := h.normal k.ofConv X hX
      refine ⟨_,⟨Y,hY,rfl⟩,fun w ↦ ?_⟩
      have hh := D.atPoint_action k.ofConv Y w
      rw [he] at hh
      exact hh.symm
  let S : Subrepresentation τ := ⟨L,fun k ↦ h₂ _ (hk k)⟩
  have hl (X : m) (w : D.V) (hw : w ∈ L) : D.action X w ∈ L := by
    obtain ⟨Y,hY,Z,rfl,he⟩ := h.separate X
    rw [map_add,LinearMap.add_apply]
    refine L.add_mem (h₁ _ ⟨Y,hY,rfl⟩ _ hw) (h₂ _ ?_ _ hw)
    have hm (U) (hu : U ∈ 𝔰) : ∀ v, D.action U (D.action Z v) = D.action Z (D.action U v) := by
      have h' := congrArg D.action (he U hu)
      rw [LieHom.map_lie,Ring.lie_def,map_zero,sub_eq_zero] at h'
      exact fun v ↦ LinearMap.congr_fun h' v
    constructor
    · refine ⟨fun i ↦ 1,fun i v ↦ ?_⟩
      simp only [Units.val_one,Int.cast_one,one_smul]
      exact (hm _ (h.member i) v).symm
    · rintro _ ⟨U,hU,rfl⟩
      exact ⟨_,⟨U,hU,rfl⟩,hm U hU⟩
  rcases hI.2 S hl with e|e
  · exact (hn (congrArg Subrepresentation.toSubmodule e)).elim
  exact congrArg Subrepresentation.toSubmodule e

#print axioms total_of_irreducible
end PlaneRotation
end ClassicalFPP.SectionSeven
