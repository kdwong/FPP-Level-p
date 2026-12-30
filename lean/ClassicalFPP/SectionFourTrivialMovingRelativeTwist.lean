import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourTrivialStageCharacter
import ClassicalFPP.SectionFourTrivialMovingCompactRefinements

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section ShiftData

variable {A g D : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup D] [Module ℂ D]
    {P : GKCoordinates A g} [P.Presentation]

/-- A local change of parameter preserves the inducing evaluation and
intertwines the twisted Lie action and the original compact coactions. -/
structure IntermediateShiftWitness (X Y : Representations P) (χ : PairCharacter P)
    (evX : X.V →ₗ[ℂ] D) (evY : Y.V →ₗ[ℂ] D) where
  linear : X.V ≃ₗ[ℂ] Y.V
  intertwines : (pairCharacterTwist χ X).Intertwines Y linear.toLinearMap
  coaction : Y.coact.comp linear.toLinearMap = (linear.toLinearMap.rTensor A).comp X.coact
  evaluation : evY.comp linear.toLinearMap = evX

private def shiftWitnessOfExists (X Y : Representations P) (χ : PairCharacter P)
    (a : X.V →ₗ[ℂ] D) (b : Y.V →ₗ[ℂ] D)
    (h : ∃ F : X.V ≃ₗ[ℂ] Y.V, (pairCharacterTwist χ X).Intertwines Y F.toLinearMap ∧
      Y.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp X.coact ∧
      b.comp F.toLinearMap = a) : IntermediateShiftWitness X Y χ a b :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

end ShiftData

section NormalizedShift

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

variable (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ χ' : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (ζ : PairCharacter P)

private def HasEvaluationPreservingShift : Prop :=
  let S := (N.parameterFunctor χ hP).obj Z
  let T := (N.parameterFunctor χ' hP).obj Z
  ∃ F : S.V ≃ₗ[ℂ] T.V,
    (pairCharacterTwist ζ S).Intertwines T F.toLinearMap ∧
    T.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S.coact ∧
    (N.parameterEvaluation hP χ' Z).comp F.toLinearMap = N.parameterEvaluation hP χ Z

private theorem hasEvaluationPreservingShift_of_compatible
    (ζ₀ : PairCharacter N.parabolicData.parabolicPair)
    (hc : PairCharactersCompatible ζ ζ₀ N.parabolicData.parabolic.incl
      N.parabolicData.compact.coordinate.toAlgHom)
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ X, χ'.differential X = χ.differential X + ζ₀.differential X) :
    HasEvaluationPreservingShift N hP χ χ' Z ζ :=
  N.parameterEvaluation_equiv_of_parameter_shift hP χ χ' Z ζ ζ₀ hc hζ hχ hχ' hd

private def chooseEvaluationPreservingShift (h : HasEvaluationPreservingShift N hP χ χ' Z ζ) :
    IntermediateShiftWitness ((N.parameterFunctor χ hP).obj Z)
      ((N.parameterFunctor χ' hP).obj Z) ζ
      (N.parameterEvaluation hP χ Z) (N.parameterEvaluation hP χ' Z) :=
  shiftWitnessOfExists ((N.parameterFunctor χ hP).obj Z) ((N.parameterFunctor χ' hP).obj Z)
    ζ (N.parameterEvaluation hP χ Z) (N.parameterEvaluation hP χ' Z) h

end NormalizedShift

variable {n : ℕ}

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "P" a:arg => lemma47SplitParabolicPair a

section WallShift

variable (x y : Fin n → ℝ)
variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction x)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hxy : ∀ a b : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y b →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x b)

local notation "N" => lemma47SplitWallNormalizedData (n := n) x y φ hφ hBx hxy
local notation "inc" => lemma47SplitWallParabolicInclusion x y
local notation:max "χᵣ" χ:arg => (PairCharacter.pullbackAlong χ inc
    (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
    (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx))
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

include x y φ hφ hBx hxy in
/-- The compact equivalence between the two local inductions preserves evaluation
and intertwines the Lie actions after twisting by the indicated character. -/
def HasWallEvaluationPreservingShift
    (χ χ' : PairCharacter (P x)) (Z : Representations.{0} (L x)) (ζ : PairCharacter (L y)) : Prop :=
  let M := lemma47SplitWallNormalizedData x y φ hφ hBx hxy
  HasEvaluationPreservingShift («P» := L y) («L» := L x) M
    (lemma47SplitWallLevi_preservesBracket y) (χᵣ χ) (χᵣ χ') Z ζ

set_option maxHeartbeats 650000 in
def HasWallEvaluationPreservingShift.witness
    (χ χ' : PairCharacter (P x)) (Z : Representations.{0} (L x)) (ζ : PairCharacter (L y))
    (h : HasWallEvaluationPreservingShift x y φ hφ hBx hxy χ χ' Z ζ) :
    IntermediateShiftWitness (((N).parameterFunctor (χᵣ χ) hL).obj Z)
      (((N).parameterFunctor (χᵣ χ') hL).obj Z) ζ
      ((N).parameterEvaluation hL (χᵣ χ) Z) ((N).parameterEvaluation hL (χᵣ χ') Z) := by
  change HasEvaluationPreservingShift («P» := L y) («L» := L x)
    (N) hL (χᵣ χ) (χᵣ χ') Z ζ at h
  exact chooseEvaluationPreservingShift («P» := L y) («L» := L x)
    (N) hL (χᵣ χ) (χᵣ χ') Z ζ h

set_option maxHeartbeats 450000 in
include x y φ hφ hBx hxy in
private theorem hasWallEvaluationPreservingShift_of_differentials
    (χ χ' : PairCharacter (P x)) (Z : Representations.{0} (L x))
    (ζ : PairCharacter (L y)) (ζ₀ : PairCharacter (P x))
    (hζ : (ζ.value : B y) = 1) (hζ₀ : (ζ₀.value : B x) = 1)
    (hχ : (χ.value : B x) = 1) (hχ' : (χ'.value : B x) = 1)
    (hpar : ∀ X : lemma47OriginalSplitParabolicLie n x,
      χ'.differential X = χ.differential X + ζ₀.differential X)
    (hcompat : ∀ X : (lemma47OriginalSplitParabolicLie n x).comap
      (lemma47OriginalSplitLeviLie n y).incl,
      ζ.differential X.val = ζ₀.differential (inc X)) :
    HasWallEvaluationPreservingShift x y φ hφ hBx hxy χ χ' Z ζ := by
  let ψ := χᵣ ζ₀
  have hc : PairCharactersCompatible ζ ψ
      (N).parabolicData.parabolic.incl (N).parabolicData.compact.coordinate.toAlgHom := by
    refine ⟨?_, hcompat⟩
    change (N).parabolicData.compact.coordinate.toAlgHom (ζ.value : B y) = (ζ₀.value : B x)
    rw [hζ, hζ₀, map_one]
  exact hasEvaluationPreservingShift_of_compatible («P» := L y) («L» := L x)
    (N) hL (χᵣ χ) (χᵣ χ') Z ζ ψ hc hζ hχ hχ' (fun X ↦ hpar (inc X))

end WallShift

variable (x : Fin n → ℝ) (E : Finset (Fin n))

local notation "d" => trivialLineMovingGrading E

variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (trivialLineMovingGrading E)) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction (trivialLineMovingGrading E)) = lemma47SplitCompactComplexRestriction x)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (href : ∀ a b : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) b →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x b)

set_option maxHeartbeats 450000 in
include hφ hBx href in
/-- On each of the two fine parabolics inside the moving Levi, the
same determinant character gives the change of parameter. The compact
identification preserves the original inducing evaluation. -/
theorem exists_trivialLineMoving_parameterShift
    (hs : ∀ i ∈ E, ∀ a : Ax, w x a = w x (.inl i) → a = .inl i)
    (χ χ' : PairCharacter (P x)) (hχ : (χ.value : B x) = 1) (hχ' : (χ'.value : B x) = 1)
    (Z : Representations.{0} (L x)) (v : ℂ)
    (hpar : ∀ X : lemma47OriginalSplitParabolicLie n x,
      χ'.differential X = χ.differential X + (trivialLineStageCharacter x E v).differential X) :
    HasWallEvaluationPreservingShift x d φ hφ hBx href χ χ' Z
      (trivialLineMovingLeviCharacter E v) := by
  refine hasWallEvaluationPreservingShift_of_differentials x d φ hφ hBx href χ χ' Z
    (trivialLineMovingLeviCharacter E v) (trivialLineStageCharacter x E v) rfl rfl hχ hχ' hpar ?_
  intro X
  rw [trivialLineMovingLeviCharacter_differential, trivialLineStageCharacter_differential x E v hs]
  rfl

end ClassicalFPP.SectionFour
