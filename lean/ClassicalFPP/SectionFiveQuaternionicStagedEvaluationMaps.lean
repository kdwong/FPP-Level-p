import ClassicalFPP.SectionFiveQuaternionicCoordinateTransportLinear
import ClassicalFPP.SectionFiveQuaternionicZeroStageTransport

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

private def compactEvaluationHom {A B g l V : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hχ : (χ.value : B) = 1) (c : TauCeti.Comodule ℂ A V) :
    let S := (N.parameterFunctor χ hP).obj Z
    letI := S.coaction
    letI := c
    letI := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
    letI := Z.coaction
    ∀ f : TauCeti.Comodule.Hom ℂ A V S.V,
      TauCeti.Comodule.Hom ℂ B V Z.V := by
  unfold OrdinaryInduction.NormalizedData.parameterFunctor
  intro S f
  letI := c
  letI := S.coaction
  letI := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  letI := Z.coaction
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  letI := W.coaction
  let ef := N.parameterEvaluationCompactHom hP χ Z c f
  let E : V →ₗ[ℂ] Z.V := ef.toLinearMap
  refine ⟨E, ?_⟩
  have he : TensorProduct.map E LinearMap.id ∘ₗ
      (corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c).coact =
      W.coaction.coact ∘ₗ E := ef.map_coact
  have hw : W.coaction = Z.coaction := N.parameterFibre_coaction_eq χ Z hχ
  exact he.trans (congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ d.coact.comp E) hw)

/-- On a compact multiplicity space, evaluation determines a map into
normalized ordinary induction when the compact and parabolic Lie
algebras span the ambient algebra. -/
theorem normalizedEvaluation_compact_injective {A B g l V : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hs : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (c : TauCeti.Comodule ℂ A V) :
    let S := (N.parameterFunctor χ hP).obj Z
    letI := S.coaction
    letI := c
    ∀ f g : TauCeti.Comodule.Hom ℂ A V S.V,
      (∀ z, N.parameterEvaluation hP χ Z (f z) = N.parameterEvaluation hP χ Z (g z)) →
        f = g := by
  unfold OrdinaryInduction.NormalizedData.parameterFunctor
  intro S f g he
  letI := c
  letI := S.coaction
  letI := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  letI := (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coaction
  apply N.parameterEvaluationCompactHom_injective hP χ Z hs c
  exact TauCeti.Comodule.Hom.ext he

/-- Evaluation through an intermediate induced module intertwines the
compact actions, including the change of coordinates on the coarse pair. -/
theorem stagedEvaluation_colinear
    {A B C g l h V : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup V] [Module ℂ V]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (X : Representations.{0} L)
    (hχ : (χ.value : B) = 1)
    (φ : B →ₐc[ℂ] C) (i : h →ₗ⁅ℂ⁆ l)
    [(coordinateRestrictedPair L φ).Presentation]
    (hi : i.comp Q.inclusion = (coordinateRestrictedPair L φ).inclusion)
    (ha : (i.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (coordinateRestrictedPair L φ).adjoint.coact.comp i.toLinearMap)
    (Y : Representations.{0} Q)
    (a : (Representations.restrictCompactFunctor (coordinatePairRestriction L φ) ⋙
      Representations.restrictLieFunctor i hi ha).obj X ≅ Y)
    {S : Representations.{0} P} (b : S ≅ (N.parameterFunctor χ hP).obj X)
    (r : A →ₐc[ℂ] C) (hr : φ.comp N.parabolicData.compact.coordinate = r)
    (c : TauCeti.Comodule ℂ A V) :
    letI := c
    letI := S.coaction
    ∀ f : TauCeti.Comodule.Hom ℂ A V S.V,
      let E := (coordinateTransportLinear L Q φ i hi ha X Y a).comp
        ((N.parameterEvaluation hP χ X).comp (Representations.linearMap b.hom))
      (TensorProduct.map (E.comp f.toLinearMap) LinearMap.id).comp
        (corestrictRationalComodule r.toCoalgHom c).coact =
          Y.coaction.coact.comp (E.comp f.toLinearMap) := by
  letI := c
  letI := S.coaction
  intro f
  letI := ((N.parameterFunctor χ hP).obj X).coaction
  let sf := (Representations.toComoduleHom (Representations.morphism_intertwines b.hom)).comp f
  let d := corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  letI := d
  letI := X.coaction
  let ef := compactEvaluationHom N hP χ X hχ c sf
  let F := (coordinateTransportLinear L Q φ i hi ha X Y a).comp ef.toLinearMap
  have he := coordinateTransportLinear_colinear L Q φ i hi ha X Y a d ef
  have hd : corestrictRationalComodule φ.toCoalgHom d =
      corestrictRationalComodule r.toCoalgHom c :=
    (corestrictRationalComodule_comp N.parabolicData.compact.coordinate φ c).trans
      (congrArg (fun k : A →ₐc[ℂ] C ↦ corestrictRationalComodule k.toCoalgHom c) hr)
  exact (congrArg (fun d : TauCeti.Comodule ℂ C V ↦
    (TensorProduct.map F LinearMap.id).comp d.coact) hd.symm).trans he

/-- An endomorphism of the intermediate coefficient commutes with partial
evaluation after inducing it and conjugating by the stages isomorphism. -/
theorem stagedEvaluation_projector
    {A B g l W : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup W] [Module ℂ W]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (X : Representations.{0} L)
    {S : Representations.{0} P} (b : S ≅ (N.parameterFunctor χ hP).obj X)
    (t : X.V →ₗ[ℂ] W) (p : X ⟶ X) (q : W →ₗ[ℂ] W)
    (hp : ∀ z, t (Representations.linearMap p z) = q (t z))
    (σ : S ⟶ S) (hσ : σ = b.hom ≫ (N.parameterFunctor χ hP).map p ≫ b.inv) (z : S.V) :
    let E := t.comp ((N.parameterEvaluation hP χ X).comp (Representations.linearMap b.hom))
    E (Representations.linearMap σ z) = q (E z) := by
  subst σ
  let w := Representations.linearMap b.hom z
  let v := Representations.linearMap ((N.parameterFunctor χ hP).map p) w
  have hc : Representations.linearMap b.hom (Representations.linearMap b.inv v) = v :=
    LinearMap.congr_fun (congrArg Representations.linearMap b.inv_hom_id) v
  have hm := (congrArg (N.parameterEvaluation hP χ X) hc).trans
    (LinearMap.congr_fun (N.parameterEvaluation_map hP χ X p) w)
  exact (congrArg t hm).trans (hp (N.parameterEvaluation hP χ X w))

end ClassicalFPP.SectionFive
