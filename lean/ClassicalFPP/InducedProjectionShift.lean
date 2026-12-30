import ClassicalFPP.StageRestrictionCovariance
import ClassicalFPP.SectionFourTrivialIntermediateComparison

/-! Transport of an induced endomorphism through a central twist. -/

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


variable {N : NormalizedData P Q} {hP : EnvelopingCoaction.PreservesBracket P.adjoint}
    {χ : PairCharacter N.parabolicData.parabolicPair}
    {R : X.V →ₗ[ℂ] Y.V}


variable {D : Type} [AddCommGroup D] [Module ℂ D]
    {X' : Representations.{0} P}

/-- The compact identification respects evaluation in the inner
coefficient, provided it respects evaluation in the original fibre. -/
theorem IsStageRestriction.shift
    {χ' : PairCharacter N.parabolicData.parabolicPair}
    {R' : X'.V →ₗ[ℂ] Y.V}
    (hR : IsStageRestriction N hP χ (X := X) (U := Y) R)
    (hR' : IsStageRestriction N hP χ' (X := X') (U := Y) R')
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (η : Y.V →ₗ[ℂ] D)
    (hη : ∀ y, (∀ k : WithConv (B →ₐ[ℂ] ℂ), η (atPoint k.ofConv Y.coaction y) = 0) → y = 0)
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction))
    (he : ∀ x, η (R' (E x)) = η (R x)) (v : X.V) : R' (E v) = R v := by
  apply sub_eq_zero.mp
  apply hη
  intro k
  let p := k.ofConv.comp N.parabolicData.compact.coordinate.toAlgHom
  have ha : E (atPoint p X.coaction v) = atPoint p X'.coaction (E v) :=
    E.toIntertwiningMap.isIntertwining _ _ (WithConv.toConv p) v
  rw [map_sub, map_sub, hR.compact hχ, hR'.compact hχ', ← ha, he, sub_self]

/-- Central twists leave the compact action of an endomorphism
induced from a fixed inner coefficient unchanged. -/
theorem inducedThroughStage_shift
    {χ' : PairCharacter N.parabolicData.parabolicPair}
    (e : X ≅ (N.parameterFunctor χ hP).obj Y)
    (e' : X' ≅ (N.parameterFunctor χ' hP).obj Y)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (η : Y.V →ₗ[ℂ] D)
    (hη : ∀ y, (∀ k : WithConv (B →ₐ[ℂ] ℂ), η (atPoint k.ofConv Y.coaction y) = 0) → y = 0)
    (ε : X.V →ₗ[ℂ] D) (ε' : X'.V →ₗ[ℂ] D)
    (he : (η.comp (N.parameterEvaluation hP χ Y)).comp (Representations.linearMap e.hom) = ε)
    (he' : (η.comp (N.parameterEvaluation hP χ' Y)).comp (Representations.linearMap e'.hom) = ε')
    (hε : ∀ x, (∀ k : WithConv (A →ₐ[ℂ] ℂ), ε' (atPoint k.ofConv X'.coaction x) = 0) → x = 0)
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction))
    (hE : ∀ x, ε' (E x) = ε x) (p : Y ⟶ Y) :
    IntertwinesCompactShifts X X X' X'
      (inducedThroughStage N hP χ e p) (inducedThroughStage N hP χ' e' p) E E := by
  let S := (N.parameterEvaluation hP χ Y).comp (Representations.linearMap e.hom)
  let S' := (N.parameterEvaluation hP χ' Y).comp (Representations.linearMap e'.hom)
  have hs : IsStageRestriction N hP χ (X := X) (U := Y) S := ⟨e, rfl⟩
  have hs' : IsStageRestriction N hP χ' (X := X') (U := Y) S' := ⟨e', rfl⟩
  have h₀ (x : X.V) : η (S x) = ε x := LinearMap.congr_fun he x
  have h₁ (x : X'.V) : η (S' x) = ε' x := LinearMap.congr_fun he' x
  have hw := hs.shift hs' hχ hχ' η hη E (fun x ↦ (h₁ _).trans ((hE x).trans (h₀ x).symm))
  let M := inducedThroughStage N hP χ e p
  let M' := inducedThroughStage N hP χ' e' p
  have hm (x : X.V) : S (Representations.linearMap M x) = Representations.linearMap p (S x) :=
    inducedThroughStage_evaluation (N := N) (hP := hP) (χ := χ) e p rfl x
  have hm' (x : X'.V) : S' (Representations.linearMap M' x) = Representations.linearMap p (S' x) :=
    inducedThroughStage_evaluation (N := N) (hP := hP) (χ := χ') e' p rfl x
  let f := (restrictMorphismToAllPoints M').comp E.toIntertwiningMap
  let g := E.toIntertwiningMap.comp (restrictMorphismToAllPoints M)
  have hv (x : X.V) : ε' (f x) = ε' (g x) := by
    change ε' (Representations.linearMap M' (E x)) = ε' (E (Representations.linearMap M x))
    rw [← h₁, ← h₁ (E _), hw, hm', hm, hw]
  have h := compactIntertwiner_eq_of_orbit_separating_evaluation (K := WithConv (A →ₐ[ℂ] ℂ))
    (pointRepresentation X.coaction) (pointRepresentation X'.coaction) ε' hε f g hv
  exact fun x ↦ DFunLike.congr_fun h x

end ClassicalFPP.SectionFour
