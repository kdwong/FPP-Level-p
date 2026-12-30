import ClassicalFPP.SplitFlagSeries
import ClassicalFPP.SplitTemperedInduction
import ClassicalFPP.SectionFourSplitFlagEvaluation

/-! Relative parabolics with a common outer induction. -/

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

variable {d c : Fin n → ℝ}

/-- The parabolic of the coarse Levi is the intersection with the
fine parabolic. Its projection is obtained by restricting the fine
projection. A twist by a split character has trivial compact part. -/
structure SplitFibre.Relative (D : SplitFibre d) (c : Fin n → ℝ)
    (M : NormalizedData (L c) D.pair)
    (ξ : PairCharacter M.parabolicData.parabolicPair) : Prop where
  refines : ∀ i j, w c i < w c j → w d i < w d j
  parabolic : M.parabolicData.parabolic = (par d).comap (l c).incl
  restriction : M.parabolicData.compact.coordinate.comp (res c) = D.compact
  projection : ∀ Y : M.parabolicData.parabolic, ∀ X : par d, Y.val.val = X.val →
      M.parabolicData.projection Y = D.projection (lemma47OriginalSplitLeviProjection n d X)
  compact : (ξ.value : D.C) = 1

/-- At zero the inner induction is a unitary induction from the
discrete coefficient. -/
theorem SplitFibre.Relative.at_zero {D : SplitFibre d} {M : NormalizedData (L c) D.pair}
    {ξ : PairCharacter M.parabolicData.parabolicPair} (h : D.Relative c M ξ)
    (hD : DiscreteSplitFibre d D.pair D.compact D.projection D.module)
    (hξ : ∀ Y, ξ.differential Y = 0) :
    RelativeSplitInduction d c M ξ D.module := by
  refine ⟨h.refines, h.parabolic, ⟨D.projection, ?_, h.projection⟩, h.compact, hξ⟩
  rw [h.restriction]
  exact hD

/-- Either choice of parabolic with the indicated split Levi and real
parameter. The projection is specified as a map into the ambient Lie
algebra so the same Levi may be used for the opposite parabolic. -/
structure SplitOuter (c d u : Fin n → ℝ) (N : NormalizedData P (L c))
    (χ : PairCharacter N.parabolicData.parabolicPair) : Prop where
  same : ∀ i j, w c i = w c j ↔ w d i = w d j
  parabolic : N.parabolicData.parabolic = par d
  compact : N.parabolicData.compact.coordinate = res c
  projection : ∀ X : N.parabolicData.parabolic, ∀ Y : par d, X.val = Y.val →
    (N.parabolicData.projection X).val = (lemma47OriginalSplitLeviProjection n d Y).val
  trivial : (χ.value : B c) = 1
  differential : ∀ X, χ.differential X =
    ∑ i : Fin n, (u i : ℂ) * ((E) X.val).val (.inl i) (.inl i)

/-- One relative induction and its evaluation. -/
structure SplitStage (D : SplitFibre d) (c : Fin n → ℝ) where
  data : NormalizedData (L c) D.pair
  twist : PairCharacter data.parabolicData.parabolicPair
  relative : D.Relative c data twist

namespace SplitStage

variable {D : SplitFibre d} (R : SplitStage D c)

abbrev standard : Representations.{0} (L c) :=
  (R.data.parameterFunctor R.twist (splitStage_levi_preservesBracket c)).obj D.module

abbrev evaluation : R.standard.V →ₗ[ℂ] D.module.V :=
  R.data.parameterEvaluation (splitStage_levi_preservesBracket c) R.twist D.module

end SplitStage

/-- The comparison with the induced representation in stages preserves
the evaluation at the identity, with the two evaluations taken in order. -/
def EvaluatesInStages {D : SplitFibre d} (R : SplitStage D c)
    {X : Representations.{0} P} (ε : X.V →ₗ[ℂ] D.module.V)
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    (j : X ≅ (N.parameterFunctor χ (P₀).preservesBracket).obj R.standard) : Prop :=
  (R.evaluation.comp (N.parameterEvaluation (P₀).preservesBracket χ R.standard)).comp
    (Representations.linearMap j.hom) = ε

end ClassicalFPP.SectionFour
