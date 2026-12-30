import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45PlaneFibre

/-! Evaluation after the change of compact frame in Proposition 4.5. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

/-- Suppose two compact identifications preserve evaluation and the two changes of
frame evaluate by the same translation and the same map on the inducing space.
Then the compact identification of the selected vectors is the prescribed one. -/
theorem planeRay_origin_identification
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {W₀ W X₀ X : Representations.{0} P}
    (a₀ : W₀ ≅ X₀) (a : W ≅ X)
    {Z V : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
    (p₀ : X₀.V →ₗ[ℂ] Z) (p : X.V →ₗ[ℂ] Z)
    (q₀ : W₀.V →ₗ[ℂ] V) (q : W.V →ₗ[ℂ] V) (e : V →ₗ[ℂ] Z) (k : A →ₐ[ℂ] ℂ)
    (F₀ : W₀.V ≃ₗ[ℂ] W₀.V) (F : W₀.V ≃ₗ[ℂ] W.V)
    (hF₀ : F₀.toLinearMap.rTensor A ∘ₗ W₀.coact = W₀.coact ∘ₗ F₀.toLinearMap)
    (hF : F.toLinearMap.rTensor A ∘ₗ W₀.coact = W.coact ∘ₗ F.toLinearMap)
    (he₀ : ∀ y, q₀ (F₀ y) = q₀ y) (he : ∀ y, q (F y) = q₀ y)
    (ha₀ : p₀.comp (Representations.linearMap a₀.hom) =
      e.comp (q₀.comp (atPoint k W₀.coaction)))
    (ha : p.comp (Representations.linearMap a.hom) =
      e.comp (q.comp (atPoint k W.coaction))) :
    letI := X₀.coaction
    letI := X.coaction
    letI := W₀.coaction
    ∀ (j : TauCeti.Comodule.Hom ℂ A X.V X₀.V), Function.Injective j →
      (∀ x, p₀ (j x) = p x) →
      (∀ f b : TauCeti.Comodule.Hom ℂ A W₀.V X₀.V, (∀ y, p₀ (f y) = p₀ (b y)) → f = b) →
      ∀ (u₀ : W₀.V) (u : W.V),
        j (Representations.linearMap a.hom u) = Representations.linearMap a₀.hom u₀ →
        F (F₀.symm u₀) = u := by
  letI := X₀.coaction
  letI := X.coaction
  letI := W₀.coaction
  letI := W.coaction
  intro j hinj hj cancel u₀ u hu
  let b : TauCeti.Comodule.Hom ℂ A W₀.V W.V := ⟨F.toLinearMap, hF⟩
  let b₀ : TauCeti.Comodule.Hom ℂ A W₀.V W₀.V := ⟨F₀.toLinearMap, hF₀⟩
  let i := Representations.toComoduleHom (Representations.morphism_intertwines a.hom)
  let i₀ := Representations.toComoduleHom (Representations.morphism_intertwines a₀.hom)
  have h := cancel (j.comp (i.comp b)) (i₀.comp b₀) (fun y ↦ by
    have h₁ : q (atPoint k W.coaction (F y)) = q₀ (atPoint k W₀.coaction y) :=
      (congrArg q (atPoint_natural k (c := W₀.coaction) (d := W.coaction)
        F.toLinearMap hF y)).trans (he _)
    have h₂ : q₀ (atPoint k W₀.coaction (F₀ y)) = q₀ (atPoint k W₀.coaction y) :=
      (congrArg q₀ (atPoint_natural k (c := W₀.coaction) (d := W₀.coaction)
        F₀.toLinearMap hF₀ y)).trans (he₀ _)
    exact (hj (Representations.linearMap a.hom (F y))).trans
      ((LinearMap.congr_fun ha (F y)).trans ((congrArg e (h₁.trans h₂.symm)).trans
        (LinearMap.congr_fun ha₀ (F₀ y)).symm)))
  apply Representations.injective_of_mono a.hom
  apply hinj
  exact (DFunLike.congr_fun h (F₀.symm u₀)).trans
    ((congrArg (Representations.linearMap a₀.hom) (F₀.apply_symm_apply u₀)).trans hu.symm)

end ClassicalFPP.SectionFour
