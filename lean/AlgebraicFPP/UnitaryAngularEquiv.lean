import AlgebraicFPP.UnitaryAngularMap

/-! Uniqueness of a simple angular module with prescribed block characters. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {τ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ W} {u : ℝ}

/-- Among simple modules, the angular character and the labelled
infinitesimal characters determine the representation up to isomorphism. -/
theorem angular_equiv (hρ : Q.HasBlockCharacter u ρ) (hτ : Q.HasBlockCharacter u τ)
    (ha : Q.HasAngularLine u ρ) (hb : Q.HasAngularLine u τ)
    (hs : ∀ S : Submodule ℂ V, (∀ X y, y ∈ S → ρ X y ∈ S) → S = ⊥ ∨ S = ⊤)
    (ht : ∀ T : Submodule ℂ W, (∀ X y, y ∈ T → τ X y ∈ T) → T = ⊥ ∨ T = ⊤) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ X y, e (ρ X y) = τ X (e y) := by
  obtain ⟨v,hv,he⟩ := ha
  have hg (S : Submodule ℂ V) (hS : ∀ X y, y ∈ S → ρ X y ∈ S) (h : v ∈ S) :
      S = ⊤ := (hs S hS).resolve_left fun hz ↦ hv (hz ▸ h : v ∈ (⊥ : Submodule ℂ V))
  obtain ⟨f,hf,h⟩ := Q.angular_map hρ hτ v hv he hg hb ht
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (hs (LinearMap.ker f) ?_).resolve_right
      (fun hk ↦ hf (LinearMap.mem_ker.mp (hk.symm ▸ Submodule.mem_top)))
    intro X y hy
    rw [LinearMap.mem_ker,h,LinearMap.mem_ker.mp hy,map_zero]
  have hu : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    refine (ht (LinearMap.range f) ?_).resolve_left
      (fun hr ↦ hf (LinearMap.congr_fun (LinearMap.range_eq_bot.mp hr) v))
    rintro X _ ⟨y,rfl⟩
    exact ⟨_,h X y⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hu⟩,h⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
