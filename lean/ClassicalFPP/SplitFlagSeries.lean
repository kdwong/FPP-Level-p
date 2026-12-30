import SharedGK.Modules.Basic
import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.SplitFlagKnappSteinComposition
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.OrdinaryInductionEvaluation
/-! Real parameters and the identification of inducing spaces for
ordinary parabolic induction from a common split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

/-- A discrete coefficient in fixed coordinates.  The split centre
may be included in the Levi or separated from it. -/
structure SplitFibre (d : Fin n → ℝ) where
  C : Type
  h : Type
  [comm : CommRing C]
  [hopf : HopfAlgebra ℂ C]
  [lie : LieRing h]
  [algebra : LieAlgebra ℂ h]
  pair : GKCoordinates C h
  [presentation : pair.Presentation]
  compact : A₀ →ₐc[ℂ] C
  projection : l d →ₗ⁅ℂ⁆ h
  module : Representations.{0} pair

attribute [instance] SplitFibre.comm SplitFibre.hopf SplitFibre.lie SplitFibre.algebra SplitFibre.presentation

variable {d b c : Fin n → ℝ}

/-- The identity on the common Levi, expressed on its compact
coordinates, its Lie algebra and its representation space. -/
structure SplitFibre.Identifies (F : SplitFibre b) (D : SplitFibre d)
    (j : D.module.V ≃ₗ[ℂ] F.module.V) : Prop where
  associated : ∀ i k, w b i = w b k ↔ w d i = w d k
  point : ∀ (q : D.C →ₐ[ℂ] ℂ), ∃ q' : F.C →ₐ[ℂ] ℂ,
    q.comp D.compact.toAlgHom = q'.comp F.compact.toAlgHom ∧
    ∀ z, atPoint q D.module.coaction (j.symm z) = j.symm (atPoint q' F.module.coaction z)
  infinitesimal : ∀ (X : l d) (Y : l b), X.val = Y.val → ∀ z,
    D.module.action (D.projection X) (j.symm z) =
      j.symm (F.module.action (F.projection Y) z)

/-- The actual parabolic, compact restriction and Levi projection of
the ordinary normalized induction. -/
structure SplitFibre.Induction (D : SplitFibre d) (M : NormalizedData P D.pair) : Prop where
  parabolic : M.parabolicData.parabolic = par d
  compact : M.parabolicData.compact.coordinate = D.compact
  projection : ∀ (X : M.parabolicData.parabolic) (Y : par d), X.val = Y.val →
    M.parabolicData.projection X = D.projection (lemma47OriginalSplitLeviProjection n d Y)

/-- A real linear form on the split component in diagonal coordinates.
The trace is taken once on the first half of the symplectic basis.
The half density is already part of the normalized induction. -/
structure SplitExponent {D : SplitFibre d} (M : NormalizedData P D.pair)
    (χ : PairCharacter M.parabolicData.parabolicPair) (u : Fin n → ℝ) : Prop where
  central : ∀ i k, w d i = w d k → w u i = w u k
  compact : (χ.value : D.C) = 1
  differential : ∀ X, χ.differential X =
    ∑ i : Fin n, (u i : ℂ) * ((E) X.val).val (.inl i) (.inl i)

/-- A collection of associated ordinary inductions with fixed inducing
space and real continuous parameters. All conjugations are specified
before the compact comparisons are made. -/
structure SplitFlagSeries {I V : Type} (F : SplitFibre b)
    (grade : I → Fin n → ℝ) (u : V → Fin n → ℝ) where
  coeff : ∀ a, SplitFibre (grade a)
  fibre : ∀ a, (coeff a).module.V ≃ₗ[ℂ] F.module.V
  same : ∀ a, F.Identifies (coeff a) (fibre a)
  induction : ∀ a, NormalizedData P (coeff a).pair
  ordinary : ∀ a, (coeff a).Induction (induction a)
  character : ∀ (_ : V) (a : I), PairCharacter (induction a).parabolicData.parabolicPair
  exponent : ∀ v a, SplitExponent (D := coeff a) (induction a) (character v a) (u v)

namespace SplitFlagSeries

variable {I V : Type} {F : SplitFibre b}
    {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ} (D : SplitFlagSeries F grade u)

abbrev standard (v : V) (a : I) : Representations.{0} P :=
  ((D.induction a).parameterFunctor (D.character v a) (P₀).preservesBracket).obj (D.coeff a).module

abbrev evaluation (v : V) (a : I) :=
  (D.induction a).parameterEvaluation (P₀).preservesBracket (D.character v a) (D.coeff a).module

abbrev commonEvaluation (v : V) (a : I) :=
  (D.fibre a).toLinearMap.comp (D.evaluation v a)

include D in
theorem sameLevi (a a' : I) (i j : Ax) :
    w (grade a) i = w (grade a) j ↔ w (grade a') i = w (grade a') j :=
  ((D.same a).associated i j).symm.trans ((D.same a').associated i j)

end SplitFlagSeries
end ClassicalFPP.SectionFour
