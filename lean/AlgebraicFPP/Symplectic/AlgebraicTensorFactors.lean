import AlgebraicFPP.Symplectic.AlgebraicSeparatedFactors
import AlgebraicFPP.Symplectic.AlgebraicSimpleFactors
import AlgebraicFPP.Symplectic.AlgebraicTensorAdmissible
import ClassicalFPP.CanonicalProductHarishChandra

/-! Irreducible admissible factors over the full groups of complex points. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
  {T : GKCoordinates (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (g × h)} [T.Presentation]
  (r₁ : GKCoordinates.CompactRestriction T (leftProductPair (h := h) P))
  (r₂ : GKCoordinates.CompactRestriction T (rightProductPair (g := g) Q))
  (X : Representations.{u} T)

theorem factors_of_product_maps
    {G H : Type u} [Group G] [Group H]
    (a : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (b : H →* WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))
    (ha : SeparatingPointFamily fun k ↦ (a k).ofConv)
    (hb : SeparatingPointFamily fun l ↦ (b l).ofConv)
    (e₁ : r₁.coordinate = productCoordinateFst A B)
    (e₂ : r₂.coordinate = productCoordinateSnd A B)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{u} P) (W : Representations.{u} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      ∃ E : U.V ⊗[ℂ] W.V ≃ₗ[ℂ] X.V,
        (∀ k : G, ∀ l : H, ∀ v w, E (atPoint (a k).ofConv U.coaction v ⊗ₜ[ℂ]
          atPoint (b l).ofConv W.coaction w) =
          atPoint (productPointHom A B a b (k,l)).ofConv X.coaction (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ x y v w, E (U.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
          X.action (x,y) (E (v ⊗ₜ[ℂ] w))) := by
  have h₁ : ∀ k, (a k).ofConv.comp r₁.coordinate.toAlgHom =
      (productPointHom A B a b (k,1)).ofConv :=
    by rw [e₁]; exact productPointHom_comp_fst A B a b
  have h₂ : ∀ l, (b l).ofConv.comp r₂.coordinate.toAlgHom =
      (productPointHom A B a b (1,l)).ofConv :=
    by rw [e₂]; exact productPointHom_comp_snd A B a b
  exact factors_of_separation (A₀ := A ⊗[ℝ] B) (P := T)
    (G := G) (H := H) P Q r₁ r₂ X hX hadm (productPointHom A B a b) a b
    (productPointHom_separating A B a b ha hb) ha hb h₁ h₂

private theorem full_group (R : Type u) [CommRing R] [HopfAlgebra ℂ R] :
    ∃ (G : Type u) (hG : Group G), letI := hG
      ∃ a : G →* WithConv (R →ₐ[ℂ] ℂ), Function.Surjective a :=
  ⟨WithConv (R →ₐ[ℂ] ℂ),inferInstance,MonoidHom.id _,Function.surjective_id⟩

/-- Every simple admissible product module is an exterior product of two
simple Harish–Chandra modules, with equivariance on all complex points. -/
theorem factors_of_points
    (e₁ : r₁.coordinate = productCoordinateFst A B)
    (e₂ : r₂.coordinate = productCoordinateSnd A B)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{u} P) (W : Representations.{u} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      ∃ E : U.V ⊗[ℂ] W.V ≃ₗ[ℂ] X.V,
        (∀ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), ∀ l : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ), ∀ v w, E (atPoint k.ofConv U.coaction v ⊗ₜ[ℂ]
          atPoint l.ofConv W.coaction w) =
          atPoint (productPointHom A B (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)))
            (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))) (k,l)).ofConv X.coaction (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ x y v w, E (U.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
          X.action (x,y) (E (v ⊗ₜ[ℂ] w))) := by
  obtain ⟨G,hG,a,ha⟩ := full_group (ℂ ⊗[ℝ] A)
  obtain ⟨H,hH,b,hb⟩ := full_group (ℂ ⊗[ℝ] B)
  letI := hG
  letI := hH
  have hs : SeparatingPointFamily fun k ↦ (a k).ofConv := by
    intro x y e
    apply (inferInstance : P.Presentation).separates
    intro p
    obtain ⟨k,hk⟩ := ha (toConv p)
    have he : (a k).ofConv x = (a k).ofConv y := e k
    rw [hk] at he
    exact he
  have ht : SeparatingPointFamily fun l ↦ (b l).ofConv := by
    intro x y e
    apply (inferInstance : Q.Presentation).separates
    intro p
    obtain ⟨l,hl⟩ := hb (toConv p)
    have he : (b l).ofConv x = (b l).ofConv y := e l
    rw [hl] at he
    exact he
  obtain ⟨U,W,hU,iU,hW,iW,E,hK,hL⟩ :=
    factors_of_product_maps P Q r₁ r₂ X a b hs ht e₁ e₂ hX hadm
  refine ⟨U,W,hU,iU,hW,iW,E,?_,hL⟩
  intro k l v w
  obtain ⟨k,rfl⟩ := ha k
  obtain ⟨l,rfl⟩ := hb l
  exact hK k l v w

/-- Every simple admissible product module is an exterior product of two
simple Harish–Chandra modules, with equivariance on all complex points. -/
theorem factors (X : Representations.{u} (productPairCoordinates P Q))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction) :
    ∃ (U : Representations.{u} P) (W : Representations.{u} Q),
      U.IsHarishChandra ∧ U.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      ∃ E : U.V ⊗[ℂ] W.V ≃ₗ[ℂ] X.V,
        (∀ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), ∀ l : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ), ∀ v w, E (atPoint k.ofConv U.coaction v ⊗ₜ[ℂ]
          atPoint l.ofConv W.coaction w) =
          atPoint (productPointHom A B (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)))
            (MonoidHom.id (WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))) (k,l)).ofConv X.coaction (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ x y v w, E (U.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] W.action y w) =
          X.action (x,y) (E (v ⊗ₜ[ℂ] w))) := by
  exact factors_of_points P Q (productPairCoordinates_leftRestriction P Q)
    (productPairCoordinates_rightRestriction P Q) X rfl rfl hX hadm

end ClassicalFPP.SectionFour.AlgebraicProduct
