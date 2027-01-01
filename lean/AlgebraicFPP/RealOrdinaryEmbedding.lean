import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOperatorReciprocity
import AlgebraicFPP.RealPositiveRestriction

/-! Injectivity of ordinary reciprocity for a separating system of
compact translates of the evaluation at the identity. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3200
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [U : L.Presentation]

theorem evaluation_embedding {V : Type} [AddCommGroup V] [Module ℂ V]
    (W S : Representations.{0} P) (f : W.V →ₗ[ℂ] V) (e : S.V →ₗ[ℂ] V)
    (hs : ∀ x y, (∀ k, f (W.compactAction k x) = f (W.compactAction k y)) → x = y)
    (F : W.V →ₗ[ℂ] S.V) (hF : W.Intertwines S F) (he : e.comp F = f) :
    ∃ j : W ⟶ S, Mono j ∧ e.comp (GK.linear j) = f := by
  let j : W ⟶ S := Representations.ofMap F hF
  refine ⟨j, GK.mono_of_injective j ?_, he⟩
  intro x y h
  apply hs
  intro k
  have h' : e.comp (GK.linear j) = f := he
  rw [← h',LinearMap.comp_apply,LinearMap.comp_apply,GK.group,GK.group,h]

namespace NormalizedData
variable (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

theorem embedding_of_evaluation (hχ : (χ.value : B) = 1) (W : Representations.{0} P)
    (f : W.V →ₗ[ℂ] Z.V)
    (hc : ∀ (b : B →ₐ[ℂ] ℂ) x,
      f (atPoint (b.comp N.parabolicData.compact.coordinate.toAlgHom) W.coaction x) =
        atPoint b Z.coaction (f x))
    (hl : ∀ (X : N.parabolicData.parabolic) x,
      f (W.action X.val x) = Z.action (N.parabolicData.projection X) (f x) +
        (N.halfDensity.differential X + χ.differential X) • f x)
    (hs : ∀ x y, (∀ k, f (W.compactAction k x) = f (W.compactAction k y)) → x = y) :
    ∃ j : W ⟶ (N.parameterFunctor χ hP).obj Z, Mono j ∧
      (N.parameterEvaluation hP χ Z).comp (GK.linear j) = f := by
  have h := N.represents_graph χ Z hP hχ U.separates
  have hg : Angular.GraphEquations P N.parabolicData.compact.coordinate.toAlgHom Z.coaction
      (N.operatorGraph χ Z) W f := by
    refine ⟨hc,?_⟩
    rintro _ ⟨X,rfl⟩ x
    exact (hl X x).trans (N.parameterFibre_action χ Z X (f x)).symm
  obtain ⟨F,⟨hF,he⟩,_⟩ := h.2 W f hg
  exact evaluation_embedding W _ f (N.parameterEvaluation hP χ Z) hs F hF he

#print axioms embedding_of_evaluation
end NormalizedData
end ClassicalFPP.OrdinaryInduction
