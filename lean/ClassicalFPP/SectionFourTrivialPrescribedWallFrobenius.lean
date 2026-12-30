import ClassicalFPP.SectionFourTrivialFixedFibreWallEvaluation
import ClassicalFPP.SectionFourTrivialPrescribedWallModules
import ClassicalFPP.SectionFourTrivialRelativeReciprocity

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation

section CoordinateChange

variable {A B B₀ g l U₀ : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [AddCommGroup U₀] [Module ℂ U₀]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (c₀ : TauCeti.Comodule ℂ B₀ U₀) (E : U₀ ≃ₗ[ℂ] Z.V) (C : B₀ ≃ₐc[ℂ] B)
    (hE : ∀ (q : B →ₐ[ℂ] ℂ) u, atPoint q Z.coaction (E u) =
      E (atPoint (q.comp C.toBialgHom.toAlgHom) c₀ u))

local notation "Std" => ((N.parameterFunctor χ hP).obj Z)
local notation "η" => N.parameterEvaluation hP χ Z
local notation "r" => N.parabolicData.compact.coordinate
local notation "r₀" => C.symm.toBialgHom.comp r

include hE in
private theorem exists_normalizedEvaluation_lift_in_original_coordinates
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (hχ : (χ.value : B) = 1)
    (hbij : Function.Bijective (N.parameterEvaluationCompactHom hP χ Z c))
    (hsep : AlgebraicPointsSeparate B) (f : U →ₗ[ℂ] U₀)
    (hf : ∀ (q : B₀ →ₐ[ℂ] ℂ) u,
      f (atPoint (q.comp (r₀).toAlgHom) c u) = atPoint q c₀ (f u)) :
    letI := c
    letI := (Std).coaction
    ∃ F : Hom ℂ A U (Std).V, (E.symm.toLinearMap.comp η).comp F.toLinearMap = f := by
  let f₀ := E.toLinearMap.comp f
  have hcol (q : B →ₐ[ℂ] ℂ) (u : U) :
      f₀ (atPoint (q.comp (r).toAlgHom) c u) = atPoint q Z.coaction (f₀ u) := by
    let p := q.comp C.toBialgHom.toAlgHom
    have hp : p.comp (r₀).toAlgHom = q.comp (r).toAlgHom :=
      AlgHom.ext fun a ↦ congrArg q (C.apply_symm_apply ((r) a))
    change E (f (atPoint (q.comp (r).toAlgHom) c u)) = atPoint q Z.coaction (E (f u))
    rw [← hp, hf p u, hE q (f u)]
  obtain ⟨F, hF⟩ := exists_normalizedEvaluation_lift_fixedFibre N hP χ Z c hχ hbij hsep f₀ hcol
  exact ⟨F, LinearMap.ext fun u ↦
    (congrArg E.symm (hF u)).trans (E.symm_apply_apply (f u))⟩

end CoordinateChange

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis n (Fin m) J I e g
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "fineIndex" => Option.some (complementaryFineIndex e g S k target)
local notation "fineGrading" => prescribedComplementaryFlags e g S s fineIndex
local notation "y" => s.descendingWall k
local notation "fineCoefficient" => prescribedFineCoefficient e g hg hi S s href Z fineIndex
local notation:max "fineEval" t:arg v:arg =>
  prescribedComplementaryNativeEvaluation e g hg hi S s href Z t v fineIndex

local notation "φ" => prescribedWallCompactRefinement e g S s k target
local notation "lt" => prescribedWallGrade_lt e g S s k target
local notation "sep" => prescribedWallFinePointsSeparate e g hg hi S s href Z k target
local notation "N₀" => lemma47SplitWallNormalizedData fineGrading y (φ).val (φ).property sep lt
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e fineGrading (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong (lemma47SplitWallParabolicInclusion fineGrading y)
  (lemma47SplitWallParabolicInclusion_tangent fineGrading y (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint fineGrading y (φ).val (φ).property sep)
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

/-- Every equivariant linear map into the entire inducing coefficient
extends to the relative standard module with its prescribed evaluation. -/
theorem exists_prescribedWall_relativeLift (t : J → ℂ) (v : ℂ)
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ (B y) U)
    (f : U →ₗ[ℂ] Z.V)
    (hf : ∀ q : (B x) →ₐ[ℂ] ℂ, ∀ u,
      f (atPoint (q.comp (prescribedWallOriginalCompactRestriction
        e g hg hi S s href Z k target).toAlgHom) c u) = atPoint q Z.coaction (f u)) :
    let V := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v
    letI := c
    letI := V.coaction
    ∃ F : Hom ℂ (B y) U V.V,
      (prescribedWallRelativeEvaluation e g hg hi S s href Z k target t v).comp F.toLinearMap = f := by
  intro V
  let D := fineCoefficient
  have hχ : ((ξ t v).value : B fineGrading) = 1 := rfl
  have hbij : Function.Bijective ((N₀).parameterEvaluationCompactHom hL (ξ t v) D.inducing c) :=
    lemma47SplitWall_parameterEvaluation_bijective fineGrading y (φ).val (φ).property sep lt
      (ξ t v) D.inducing c
  exact exists_normalizedEvaluation_lift_in_original_coordinates («P» := L y) («L» := L fineGrading)
    (N₀) hL (ξ t v) D.inducing Z.coaction D.equiv D.compact
    (AssociatedFineCoefficient.atPoint e g D) c hχ hbij
    (lemma47WallCompactAlgebraicPointsSeparate fineGrading) f hf

end ClassicalFPP.SectionFour
