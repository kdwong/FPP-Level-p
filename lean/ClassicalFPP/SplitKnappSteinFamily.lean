import ClassicalFPP.SplitKnappSteinValues

/-! Construction of the algebraic family from the regular compact
values. The domain is the closed cone of crossed roots. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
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

theorem hom_ext {v : V} {a t : I} {T S : D.standard v a ⟶ D.standard v t}
    (h : ∀ x, D.commonEvaluation v t (Representations.linearMap T x) =
      D.commonEvaluation v t (Representations.linearMap S x)) : T = S := by
  let _ := (D.standard v a).coaction
  let _ := (D.standard v t).coaction
  apply Representations.hom_ext
  apply LinearMap.ext
  exact D.compare_evaluations S T
    (TauCeti.Comodule.Hom.id ℂ A₀ (D.standard v a).V)
    (TauCeti.Comodule.Hom.id ℂ A₀ (D.standard v t).V) h (fun _ ↦ rfl)

variable {D} (R : D.NormalizedValues)

/-- The identity and cocycle equations follow from their values at
the inducing evaluation. No invertibility is used. -/
def NormalizedValues.family : AlgebraicKnappSteinFamily D.standard where
  regular := InPositiveCone g₀ λ₀
  diagonal := inPositiveCone_self g₀ λ₀
  operator v a t h := R.value v a t ((positiveCoroots_iff v a t).mpr h)
  identity v a := D.hom_ext (v := v) (a := a) (t := a)
    (R.identity v a ((positiveCoroots_iff v a a).mpr (inPositiveCone_self g₀ λ₀ v a)))
  cocycle v a t z ha ht hz := D.hom_ext (v := v) (a := a) (t := z)
    (R.composition v a t z ((positiveCoroots_iff v a t).mpr ha)
      ((positiveCoroots_iff v t z).mpr ht) ((positiveCoroots_iff v a z).mpr hz))

theorem NormalizedValues.trans (v : V) (a t z : I) :
    R.family.regular v a t → R.family.regular v t z → R.family.regular v a z :=
  inPositiveCone_trans g₀ λ₀ D.sameLevi v a t z

theorem NormalizedValues.regular_iff (v : V) (a t : I) :
    R.family.regular v a t ↔ InPositiveCone g₀ λ₀ v a t := Iff.rfl

theorem NormalizedValues.forward (v : V) (a t : I)
    (h : ∀ i j, w (grade a) i < w (grade a) j → w (grade t) j < w (grade t) i →
      w (u v) i ≤ w (u v) j) : R.family.regular v a t := h

/-- From matching crossed root differences to the comparison of
compact evaluations and finally the full compact maps. -/
theorem NormalizedValues.compare (a t : I) :
    CompactComparison g₀ λ₀ R.family D.commonEvaluation a t := by
  intro v v' h h' he i j hi hj
  apply D.compare_evaluations _ _ i j _ hj
  exact R.compact v v' a t _ _
    (fun p q hp hq ↦ realSplitCorootValue_eq _ _ p q (he p q hp hq)) i hi

theorem NormalizedValues.compactInvariant :
    R.family.CompactInvariantOfCrossedParameters g₀ λ₀ D.commonEvaluation :=
  fun _ _ a t ↦ R.compare a t _ _

private theorem restriction_in_stages {v : V} {a t : I}
    (A : D.standard v a ⟶ D.standard v t) (hA : D.Restricts v a t A)
    (c : Fin n → ℝ) (M : SplitStage (D.coeff a) c) (M' : SplitStage (D.coeff t) c)
    (N : NormalizedData P (L c)) (χ : PairCharacter N.parabolicData.parabolicPair)
    (hpar : N.parabolicData.parabolic = par c)
    (hc : N.parabolicData.compact.coordinate = lemma47SplitCompactComplexRestriction c)
    (hpr : ∀ X : N.parabolicData.parabolic, ∀ Y : par c, X.val = Y.val →
      N.parabolicData.projection X = lemma47OriginalSplitLeviProjection n c Y)
    (hχ : (χ.value : B c) = 1) :
    let G := N.parameterFunctor χ (P₀).preservesBracket
    ∀ (e : D.standard v a ≅ G.obj M.standard) (e' : D.standard v t ≅ G.obj M'.standard),
      EvaluatesInStages M (D.evaluation v a) N χ e →
      EvaluatesInStages M' (D.evaluation v t) N χ e' →
      ∃ T : M.standard ⟶ M'.standard,
        A ≫ e'.hom = e.hom ≫ G.map T ∧
        NormalizedOnCircle M M' (D.fibre a) (D.fibre t) T ∧
        NormalizedOnThreeSpace M M' (D.fibre a) (D.fibre t) T := by
  intro G e e' he he'
  exact Exists.imp (fun T hh ↦ ⟨induced_operator_of_restriction (c := c)
    (Z := M.standard) (Z' := M'.standard) N χ e e' T A hh.1, hh.2⟩)
    (hA c M M' N χ hpar hc hpr hχ e e' he he')

set_option allowUnsafeReducibility true in
attribute [local reducible] NormalizedValues.family

/-- The ordinary operator between two associated parabolics is the
image of the relative operator under induction from their common Levi. -/
theorem NormalizedValues.in_stages {v : V} {a t : I}
    (h : R.family.regular v a t) (c : Fin n → ℝ)
    (M : SplitStage (D.coeff a) c) (M' : SplitStage (D.coeff t) c)
    (χ : PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    (hχ : (χ.value : B c) = 1) :
    let N := lemma47SplitNormalizedData c
    let G := N.parameterFunctor χ (P₀).preservesBracket
    ∀ (e : D.standard v a ≅ G.obj M.standard) (e' : D.standard v t ≅ G.obj M'.standard),
      EvaluatesInStages M (D.evaluation v a) N χ e →
      EvaluatesInStages M' (D.evaluation v t) N χ e' →
      ∃ T : M.standard ⟶ M'.standard,
        R.family.operator v a t h ≫ e'.hom = e.hom ≫ G.map T ∧
        NormalizedOnCircle M M' (D.fibre a) (D.fibre t) T ∧
        NormalizedOnThreeSpace M M' (D.fibre a) (D.fibre t) T := by
  intro N G e e' he he'
  have hpr : ∀ X : N.parabolicData.parabolic, ∀ Y : par c, X.val = Y.val →
      N.parabolicData.projection X = lemma47OriginalSplitLeviProjection n c Y :=
    fun X Y heq ↦ congrArg (lemma47OriginalSplitLeviProjection n c)
      (show (⟨X.val, X.property⟩ : par c) = Y from Subtype.ext heq)
  exact restriction_in_stages (D := D) (v := v) (a := a) (t := t)
    (R.value v a t ((positiveCoroots_iff v a t).mpr h))
    (R.restriction v a t ((positiveCoroots_iff v a t).mpr h))
    c M M' N χ rfl rfl hpr hχ e e' he he'

end SplitFlagSeries
end ClassicalFPP.SectionFour
