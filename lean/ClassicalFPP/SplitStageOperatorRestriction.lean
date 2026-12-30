import ClassicalFPP.SplitKnappSteinFamily
import ClassicalFPP.SectionFourWallInduction
import ClassicalFPP.SectionFourTrivialIntermediateComparison

/-! Evaluation of a normalized operator on a prescribed pair of restrictions. -/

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

open AlgebraicKnappSteinFamily

variable {I V : Type} {b : Fin n → ℝ} {F : SplitFibre b}
    {grade : I → Fin n → ℝ} {u : V → Fin n → ℝ}
    (D : SplitFlagSeries F grade u)

local notation "g₀" => (fun a ↦ w (grade a))
local notation "λ₀" => (fun v ↦ w (u v))


namespace SplitFlagSeries

variable {D} (R : D.NormalizedValues)

/-- The identity of normalized intertwiners at the identity of
the outer compact group is intrinsic to the two restrictions.
It is independent of the isomorphisms used to realize them. -/
theorem NormalizedValues.on_restrictions {v : V} {a t : I}
    (h : R.family.regular v a t) (c : Fin n → ℝ)
    (M : SplitStage (D.coeff a) c) (M' : SplitStage (D.coeff t) c)
    (χ : PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    (hχ : (χ.value : B c) = 1)
    (r : (D.standard v a).V →ₗ[ℂ] M.standard.V)
    (s : (D.standard v t).V →ₗ[ℂ] M'.standard.V)
    (hr : IsStageRestriction (lemma47SplitNormalizedData c) (P₀).preservesBracket χ
      (X := D.standard v a) (U := M.standard) r)
    (hs : IsStageRestriction (lemma47SplitNormalizedData c) (P₀).preservesBracket χ
      (X := D.standard v t) (U := M'.standard) s)
    (he : ∀ x, M.evaluation (r x) = D.evaluation v a x)
    (he' : ∀ x, M'.evaluation (s x) = D.evaluation v t x) :
    ∃ T : M.standard ⟶ M'.standard,
      RestrictsToOperator (D.standard v a) (D.standard v t) M.standard M'.standard
        (R.family.operator v a t h) T r s ∧
      NormalizedOnCircle M M' (D.fibre a) (D.fibre t) T ∧
      NormalizedOnThreeSpace M M' (D.fibre a) (D.fibre t) T := by
  let e := hr.choose
  let e' := hs.choose
  let N := lemma47SplitNormalizedData c
  have hpr : ∀ X : N.parabolicData.parabolic, ∀ Y : par c, X.val = Y.val →
      N.parabolicData.projection X = lemma47OriginalSplitLeviProjection n c Y :=
    fun X Y heq ↦ congrArg (lemma47OriginalSplitLeviProjection n c)
      (show (⟨X.val, X.property⟩ : par c) = Y from Subtype.ext heq)
  have hf := R.restriction v a t ((positiveCoroots_iff v a t).mpr h) c M M'
    N χ rfl rfl hpr hχ e e'
    (LinearMap.ext fun x ↦ (congrArg M.evaluation (LinearMap.congr_fun hr.choose_spec x)).trans (he x))
    (LinearMap.ext fun x ↦ (congrArg M'.evaluation (LinearMap.congr_fun hs.choose_spec x)).trans (he' x))
  refine ⟨hf.choose, fun x ↦ ?_, hf.choose_spec.2⟩
  exact (LinearMap.congr_fun hs.choose_spec _).symm.trans
    ((LinearMap.congr_fun hf.choose_spec.1 x).trans
      (congrArg (Representations.linearMap hf.choose) (LinearMap.congr_fun hr.choose_spec x)))

end SplitFlagSeries
end ClassicalFPP.SectionFour
