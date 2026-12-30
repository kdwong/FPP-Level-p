import ClassicalFPP.SectionFiveQuaternionicEvaluationDetermines

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1200000 in
/-- Suppose evaluation factors through a fixed intermediate compact module.
If both evaluations distinguish compact intertwiners, any change of compact
coordinates preserving total evaluation intertwines the endomorphisms induced
by a fixed endomorphism of the intermediate module. -/
theorem compactEvaluation_intertwines_projectors
    {A B g l W U I J : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    [AddCommMonoid W] [Module ℂ W] [AddCommMonoid U] [Module ℂ U]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (X : I → Representations.{0} P) (Y : Representations.{0} Q) (r : A →ₐc[ℂ] B)
    (E : ∀ u, (X u).V →ₗ[ℂ] U) (F : Y.V →ₗ[ℂ] W) (k : W ≃ₗ[ℂ] U)
    (L : ∀ u, (X u).V →ₗ[ℂ] Y.V)
    (hE : ∀ u, CompactEvaluationDetermines (X u) (E u))
    (hF : CompactEvaluationDetermines Y F)
    (heval : ∀ u, k.toLinearMap.comp (F.comp (L u)) = E u)
    (hcol : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
      (u : I) (c : TauCeti.Comodule ℂ A V),
      letI := c
      letI := (X u).coaction
      ∀ f : TauCeti.Comodule.Hom ℂ A V (X u).V,
        (TensorProduct.map ((L u).comp f.toLinearMap) LinearMap.id).comp
            (corestrictRationalComodule r.toCoalgHom c).coact =
          Y.coaction.coact.comp ((L u).comp f.toLinearMap))
    (p : ∀ u : I, J → (X u ⟶ X u)) (q : J → (Y ⟶ Y))
    (hp : ∀ u i z, L u (Representations.linearMap (p u i) z) = Representations.linearMap (q i) (L u z))
    (o u : I) (i : J) :
    letI := (X o).coaction
    letI := (X u).coaction
    ∀ j : TauCeti.Comodule.Hom ℂ A (X o).V (X u).V,
      (∀ z, E u (j z) = E o z) →
      ∀ z, Representations.linearMap (p u i) (j z) = j (Representations.linearMap (p o i) z) := by
  letI := (X o).coaction
  letI := (X u).coaction
  intro j hj
  have hL : ∀ z, L u (j z) = L o z := by
    let c := (X o).coaction
    let d := corestrictRationalComodule r.toCoalgHom c
    letI := d
    letI := Y.coaction
    let v : TauCeti.Comodule.Hom ℂ B (X o).V Y.V :=
      ⟨(L u).comp j.toLinearMap, hcol u c j⟩
    let id := TauCeti.Comodule.Hom.id ℂ A (X o).V
    let v₀ : TauCeti.Comodule.Hom ℂ B (X o).V Y.V :=
      ⟨(L o).comp id.toLinearMap, hcol o c id⟩
    have hv : v = v₀ := by
      refine hF (X o).V d v v₀ fun z ↦ k.injective ?_
      exact (LinearMap.congr_fun (heval u) (j z)).trans
        ((hj z).trans (LinearMap.congr_fun (heval o) z).symm)
    exact fun z ↦ DFunLike.congr_fun hv z
  let a := Representations.toComoduleHom (Representations.morphism_intertwines (p u i))
  let b := Representations.toComoduleHom (Representations.morphism_intertwines (p o i))
  have ha : a.comp j = j.comp b := by
    refine hE u (X o).V (X o).coaction (a.comp j) (j.comp b) fun z ↦ ?_
    have h : L u (a (j z)) = L u (j (b z)) :=
      (hp u i (j z)).trans ((congrArg (Representations.linearMap (q i)) (hL z)).trans
        ((hp o i z).symm.trans (hL (b z)).symm))
    exact (LinearMap.congr_fun (heval u) (a (j z))).symm.trans
      ((congrArg (fun w ↦ k (F w)) h).trans (LinearMap.congr_fun (heval u) (j (b z))))
  exact fun z ↦ DFunLike.congr_fun ha z

end ClassicalFPP.SectionFive
