import ClassicalFPP.SectionFourPrescribedSplitSeries
import ClassicalFPP.SectionFourIntermediateOperatorLift
import ClassicalFPP.SectionFourPrescribedOperatorLifts
import ClassicalFPP.SplitRelativeFlag

/-! The relative determinant character and the two evaluations
in induction by stages, including a change of grading at the
initial end of the sequence. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

section

variable (y c : Fin n → ℝ)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y))
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction y)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y))
    (h : ∀ i j : Fin n ⊕ Fin n, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j → OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j)

include hf h in
/-- The parabolic and character induced inside the Levi of a
common coarsening. The compact homomorphism is induced by the
two actual compact restrictions. -/
def splitRelativeWallStage
    (Z : Representations.{0} (L y)) (χ : PairCharacter (lemma47SplitParabolicPair y))
    (hχ : (χ.value : B y) = 1) :
    SplitStage (fullLeviFibre y Z) c where
  data := lemma47SplitWallNormalizedData y c f hf hB h
  twist := χ.pullbackAlong (lemma47SplitWallParabolicInclusion y c)
    (lemma47SplitWallParabolicInclusion_tangent y c f hf hB)
    (lemma47SplitWallParabolicInclusion_adjoint y c f hf hB)
  relative := by
    refine ⟨h, rfl, hf, ?_, hχ⟩
    intro Y X he
    exact congrArg (lemma47OriginalSplitLeviProjection n y)
      (show lemma47SplitWallParabolicInclusion y c Y = X from Subtype.ext he)

private theorem transport_inducing_evaluation
    {A C g₁ g₂ : Type} [CommRing A] [CommRing C] [HopfAlgebra ℂ A] [HopfAlgebra ℂ C]
    [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    {Q : GKCoordinates A g₁} [Q.Presentation] {Q' : GKCoordinates C g₂} [Q'.Presentation]
    (M : NormalizedData Q Q') (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} Q') (χ χ' : PairCharacter M.parabolicData.parabolicPair) (hc : χ = χ')
    (he : (M.parameterFunctor χ hQ).obj Z = (M.parameterFunctor χ' hQ).obj Z) :
    transportAmbientEvaluation he (M.parameterEvaluation hQ χ' Z) =
      M.parameterEvaluation hQ χ Z := by
  subst χ'
  rfl

end

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)

local notation "x" => (orig e d)
local notation "N" => (complementaryWallTimes x (axes e S)).card
local notation "Flag" => Option (Fin (N + 1))
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, le_refl _⟩ : Ray)
local notation "g" => prescribedComplementaryFlags e d S s
local notation "Cf" => prescribedFineCoefficient e d hd he S s href Z
local notation "part" => prescribedComplementaryFlags_associated e d S s href
local notation "Std" => prescribedComplementaryStandardModule e d hd he S s href Z t
local notation "ev" => prescribedComplementaryNativeEvaluation e d hd he S s href Z t

local notation "p₀" side:max => (prescribedIntermediateSide e d S side)
local notation "initial" side:max => (prescribedIntermediateCompactRefinement e d S s href side)
local notation "χ" a:max v:max => (lemma47AssociatedDeterminantParameters e (g a)
  (plateauTrivialLineParameters S t v))

include hd he in
/-- On both sides of the first comparison the evaluation transported
from the associated grading agrees with the original evaluation. -/
theorem prescribedIntermediateAmbientEvaluation_eq (side : Bool) (v : ℂ) :
    prescribedIntermediateAmbientEvaluation e d hd he S s href Z side t v =
      ev v (p₀ side) := by
  have hχ : lemma47SplitDeterminantParameters (g (p₀ side))
      (prescribedFineDeterminantGrades e d S s (p₀ side)) (plateauTrivialLineParameters S t v) =
      χ (p₀ side) v := by
    cases side
    · exact (lemma47AssociatedDeterminantParameters_original e d _).symm
    · rfl
  exact transport_inducing_evaluation (lemma47SplitNormalizedData (g (p₀ side)))
    (P₀).preservesBracket (Cf (p₀ side)).inducing _ _ hχ
    (prescribedIntermediateAmbientStandard_eq e d hd he S s href Z side t v)

include hd he in
/-- The relative induction in the moving Levi. -/
abbrev prescribedInitialStage (side : Bool) (v : ℂ) :
    SplitStage (fullLeviFibre (g (p₀ side)) (Cf (p₀ side)).inducing) (slopes e S) :=
  splitRelativeWallStage (g (p₀ side)) (slopes e S) (initial side).val (initial side).property
    (lemma47WallCompactAlgebraicPointsSeparate _) (prescribedIntermediateSide_refines e d S s href side)
    (Cf (p₀ side)).inducing (χ (p₀ side) v) rfl

local notation "idx" k:max side:max => (Option.some (complementaryFineIndex e d S k side))
local notation "wall" k:max side:max => (prescribedWallCompactRefinement e d S s k side)

include hd he in
/-- The relative induction at each complementary wall. -/
abbrev prescribedAdjacentStage (k : Fin N) (side : Bool) (v : ℂ) :
    SplitStage (fullLeviFibre (g (idx k side)) (Cf (idx k side)).inducing) (s.descendingWall k) :=
  splitRelativeWallStage (g (idx k side)) (s.descendingWall k) (wall k side).val (wall k side).property
    (prescribedWallFinePointsSeparate e d hd he S s href Z k side)
    (prescribedWallGrade_lt e d S s k side)
    (Cf (idx k side)).inducing (χ (idx k side) v) rfl

end ClassicalFPP.SectionFour
