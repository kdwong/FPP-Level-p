import ClassicalFPP.StagesRestrictNested
import ClassicalFPP.SplitRelativeFlag
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation
import ClassicalFPP.SectionFourTrivialWallPointSeparation

/-! Transitivity of a split restriction through an intermediate Levi. -/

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


variable {d c z : Fin n → ℝ} {F : SplitFibre d}

/-- The compact translates of relative evaluation separate the
inner module of every coarsening. -/
theorem SplitStage.separates (R : SplitStage F c) :
    ∀ y, (∀ k : WithConv ((B c) →ₐ[ℂ] ℂ),
      R.evaluation (atPoint k.ofConv R.standard.coaction y) = 0) → y = 0 := by
  apply R.data.parameterEvaluation_orbit_separating (splitStage_levi_preservesBracket c)
    F.module R.twist (lemma47WallCompactAlgebraicPointsSeparate c)
  rw [R.relative.parabolic]
  exact lemma47Split_relative_compact_span d c

theorem splitLeviProjection_surjective (c : Fin n → ℝ) :
    Function.Surjective (lemma47SplitNormalizedData c).parabolicData.projection := by
  intro X
  exact ⟨LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n c) X,
    lemma47OriginalSplitLeviProjection_retraction n c X⟩

local notation "M" => lemma47SplitNormalizedData z
local notation "N" => lemma47SplitNormalizedData c

/-- Restriction of an operator induced from the zero Levi to the
intermediate Levi. No irreducibility of either relative induction
is needed. -/
theorem split_stage_descent
    (h : ∀ i j, w z i < w z j → w c i < w c j)
    {X : Representations.{0} P} (V : SplitStage F z) (W : SplitStage F c)
    (χ : PairCharacter (M).parabolicData.parabolicPair)
    (ψ : PairCharacter (N).parabolicData.parabolicPair)
    (hχ : (χ.value : B z) = 1) (hψ : (ψ.value : B c) = 1)
    (hs : Function.Surjective ((M).parameterEvaluation (P₀).preservesBracket χ V.standard))
    (R : X.V →ₗ[ℂ] V.standard.V)
    (hR : IsStageRestriction (M) (P₀).preservesBracket χ (X := X) (U := V.standard) R)
    (e : X ≅ ((N).parameterFunctor ψ (P₀).preservesBracket).obj W.standard)
    (he : EvaluatesInStages W (V.evaluation.comp R) (N) ψ e)
    (p : W.standard ⟶ W.standard) :
    ∃ t : V.standard ⟶ V.standard, ∀ v,
      R (Representations.linearMap (inducedThroughStage (N) (P₀).preservesBracket ψ e p) v) =
        Representations.linearMap t (R v) := by
  obtain ⟨f, hf⟩ := exists_splitStageCompactRestriction c z h
  exact IsStageRestriction.descend_from_refinement (X := X) (Y := V.standard)
    (Z := W.standard) (M) (N) (P₀).preservesBracket χ ψ hχ hψ
    (lemma47WallCompactAlgebraicPointsSeparate z) f hf hs (splitLeviProjection_surjective z)
    R hR e V.evaluation W.evaluation V.separates W.separates (Eq.symm he) p

end ClassicalFPP.SectionFour
