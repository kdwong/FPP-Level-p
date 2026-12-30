import ClassicalFPP.SplitKnappSteinFamily
import ClassicalFPP.SplitDeterminantStages

/-! The long image on the specified tempered summand. -/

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

/-- Factor through the zero Levi, keeping the positive outer
determinant twist. This applies separately to each summand of any
finite splitting of the inner representation. -/
theorem NormalizedValues.long_image
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (R : D.NormalizedValues)
    {v : V} {a t : I}
    (hD : DiscreteSplitFibre (grade a) (D.coeff a).pair (D.coeff a).compact
      (D.coeff a).projection (D.coeff a).module)
    (h : R.family.regular v a t)
    (hopp : ∀ i j, w (grade t) i < w (grade t) j ↔ w (grade a) j < w (grade a) i)
    {c : Fin n → ℝ} (M : SplitStage (D.coeff a) c) (hz : ∀ X, M.twist.differential X = 0)
    (hpos : ∀ i j, w c i < w c j ↔ w (u v) i < w (u v) j)
    (ψ : ℝ → ℂ) (hψ : ∀ z, ψ (-z) = -ψ z) (hu : ∀ i, ψ (c i) = (u v i : ℂ)) :
    let N := lemma47SplitNormalizedData c
    let χ := zeroPrincipalStageParameter c ψ
    let G := N.parameterFunctor χ (P₀).preservesBracket
    ∀ (e : D.standard v a ≅ G.obj M.standard), EvaluatesInStages M (D.evaluation v a) N χ e →
    ∀ {k : ℕ} {U : Fin k → Representations.{0} (L c)}
      (B₀ : Bicone U), (∀ i, (U i).IsIrreducible) →
      ∀ (eT : M.standard ≅ B₀.pt) (i : Fin k),
        SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
          (G.map (B₀.ι i ≫ eT.inv) ≫ e.inv ≫ R.family.operator v a t h) := by
  intro N χ G e he k U B₀ hi eT i
  have hN := splitOuter_of_odd c (u v) ψ hψ hu
  have hr := M.relative.at_zero hD hz
  have hf := R.opposite v a t ((positiveCoroots_iff v a t).mpr h) hopp
    c M hpos hz N χ hN e he
  exact hf.positive (hSplitImage := hSplitImage) hr hN hpos B₀ hi eT i

end SplitFlagSeries
end ClassicalFPP.SectionFour
