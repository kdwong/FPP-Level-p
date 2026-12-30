import ClassicalFPP.StageRestrictionCovariance
import ClassicalFPP.NestedLeviKernels

/-! Transitivity on a single morphism. -/

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X : Representations.{0} P} {Y : Representations.{0} Q}


open OrdinaryInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {C l' E : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing l'] [LieAlgebra ℂ l'] {Q' : GKCoordinates C l'} [Q'.Presentation]
    {Z : Representations.{0} Q'} [AddCommGroup E] [Module ℂ E]

/-- Let the parabolic of the smaller Levi refine the parabolic of
the larger Levi. A morphism induced from the smaller Levi acts by
a relative morphism under restriction to the larger Levi. -/
theorem IsStageRestriction.descend_from_refinement
    (M : NormalizedData P Q) (N : NormalizedData P Q')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter M.parabolicData.parabolicPair)
    (ψ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : C) = 1)
    (hB : AlgebraicPointsSeparate B)
    (f : B →ₐc[ℂ] C) (hf : f.comp M.parabolicData.compact.coordinate =
      N.parabolicData.compact.coordinate)
    (hs : Function.Surjective (M.parameterEvaluation hP χ Y))
    (hπ : Function.Surjective M.parabolicData.projection)
    (R : X.V →ₗ[ℂ] Y.V) (hR : IsStageRestriction M hP χ (X := X) (U := Y) R)
    (e : X ≅ (N.parameterFunctor ψ hP).obj Z)
    (a : Y.V →ₗ[ℂ] E) (b : Z.V →ₗ[ℂ] E)
    (ha : ∀ z, (∀ k : WithConv (B →ₐ[ℂ] ℂ), a (atPoint k.ofConv Y.coaction z) = 0) → z = 0)
    (hb : ∀ z, (∀ k : WithConv (C →ₐ[ℂ] ℂ), b (atPoint k.ofConv Z.coaction z) = 0) → z = 0)
    (h : a.comp R = (b.comp (N.parameterEvaluation hP ψ Z)).comp (Representations.linearMap e.hom))
    (p : Z ⟶ Z) :
    ∃ t : Y ⟶ Y, ∀ v, R (Representations.linearMap (inducedThroughStage N hP ψ e p) v) =
      Representations.linearMap t (R v) := by
  let S := (N.parameterEvaluation hP ψ Z).comp (Representations.linearMap e.hom)
  have hS : IsStageRestriction N hP ψ (X := X) (U := Z) S := ⟨e, rfl⟩
  apply descends_to_levi (X := X) (Y := Y) M.parabolicData.compact.coordinate.toAlgHom hB
    R (hR.surjective hs) (hR.compact hχ) (hR.lie hπ)
  exact nested_restriction_invariant (X := X) (Y := Y) (Z := Z)
    M.parabolicData.compact.coordinate.toAlgHom N.parabolicData.compact.coordinate.toAlgHom
    f.toAlgHom (congrArg BialgHom.toAlgHom hf)
    R S (hR.compact hχ) (hS.compact hψ) a b (LinearMap.congr_fun h) ha hb _ p
    (inducedThroughStage_evaluation (N := N) (χ := ψ) (hP := hP) e p rfl)

end ClassicalFPP.SectionFour
