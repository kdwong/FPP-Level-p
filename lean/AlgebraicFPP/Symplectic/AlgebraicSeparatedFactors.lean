import AlgebraicFPP.Symplectic.AlgebraicSimpleFactors
import AlgebraicFPP.Symplectic.AlgebraicTensorAdmissible
import ClassicalFPP.CanonicalProductHarishChandra

/-! Irreducible admissible factors for arbitrary separating families of points. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ A₁ A₂ G H g h : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (g × h)} [P.Presentation]
  (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g) [Q₁.Presentation] (Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h) [Q₂.Presentation]
  (r₁ : GKCoordinates.CompactRestriction P (leftProductPair (h := h) Q₁))
  (r₂ : GKCoordinates.CompactRestriction P (rightProductPair (g := g) Q₂))
  (X : Representations.{u} P)

theorem factors_of_separation
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (h₁ : ∀ k, (ε₁ k).ofConv.comp r₁.coordinate.toAlgHom = (ε (k, 1)).ofConv)
    (h₂ : ∀ l, (ε₂ l).ofConv.comp r₂.coordinate.toAlgHom = (ε (1, l)).ofConv) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      ∃ E : Y₁.V ⊗[ℂ] Y₂.V ≃ₗ[ℂ] X.V,
        (∀ k l v w, E (atPoint (ε₁ k).ofConv Y₁.coaction v ⊗ₜ[ℂ]
          atPoint (ε₂ l).ofConv Y₂.coaction w) =
          atPoint (ε (k, l)).ofConv X.coaction (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ Z Y v w, E (Y₁.action Z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action Y w) =
          X.action (Z, Y) (E (v ⊗ₜ[ℂ] w))) := by
  obtain ⟨U,W,hU,hW,E,hk,hl⟩ :=
    simple_factors Q₁ Q₂ r₁ r₂ X hX hadm ε ε₁ ε₂ hε hε₁ hε₂ h₁ h₂
  letI : Nontrivial U.V := hU.1
  letI : Nontrivial W.V := hW.1
  refine ⟨U,W,(U.isHC_iff_of_simple hU).mpr ?_,hU,(W.isHC_iff_of_simple hW).mpr ?_,
    hW,E,hk,hl⟩
  · let a := (ε).comp (MulEquiv.prodComm : (H) × (G) ≃* (G) × (H)).toMonoidHom
    have ha : SeparatingPointFamily fun k ↦ (a k).ofConv :=
      fun x y e ↦ hε x y fun k ↦ e (k.2,k.1)
    refine right_admissible X.coaction hadm W.coaction U.coaction a (ε₂) (ε₁) ha hε₁
      ((TensorProduct.comm ℂ W.V U.V).trans E) ?_
    intro k l w v
    exact hk l k v w
  · exact right_admissible X.coaction hadm U.coaction W.coaction
      (ε) (ε₁) (ε₂) hε hε₂ E hk

end ClassicalFPP.SectionFour.AlgebraicProduct
