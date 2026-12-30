import ClassicalFPP.SplitDeterminantStages

/-! Induction in stages at a relative zero parameter. -/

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

variable (d c : Fin n → ℝ)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))


local notation "N" => lemma47SplitNormalizedData d
local notation "M" => lemma47SplitNormalizedData c

/-- If the signed exponents agree on each coarse block, the
entire parameter is an outer twist. The relative inducing
character then has zero differential. -/
theorem splitStage_iso_of_outer_exponent (h : ∀ i j, w c i < w c j → w d i < w d j)
    (Z : Representations.{0} (L d)) (u : Fin n → ℝ)
    (ν : PairCharacter (N).parabolicData.parabolicPair)
    (hν : SplitExponent (D := fullLeviFibre d Z) (N) ν u)
    (ψ : ℝ → ℂ) (hψ : ∀ t, ψ (-t) = -ψ t) (hu : ∀ i, ψ (c i) = (u i : ℂ)) :
    let W := splitDeterminantStage d c f hf hB h Z (fun _ ↦ 0)
    let χ := zeroPrincipalStageParameter c ψ
    ∃ e : ((N).parameterFunctor ν (P₀).preservesBracket).obj Z ≅
        ((M).parameterFunctor χ (P₀).preservesBracket).obj W.standard,
      EvaluatesInStages W ((N).parameterEvaluation (P₀).preservesBracket ν Z) (M) χ e := by
  have hχ := splitOuter_of_odd c u ψ hψ hu
  have hd (X : par d) : ν.differential X =
      (zeroPrincipalStageParameter c ψ).differential (splitStageInclusion d c h X) +
        (zeroPrincipalStageParameter d (fun _ ↦ 0)).differential
          (splitStageToFine d c (splitStageProjection d c h X)) := by
    have hzero := splitDeterminantStage_zero d c f hf hB h Z (splitStageProjection d c h X)
    exact (hν.differential X).trans ((add_zero _).symm.trans
      (congrArg₂ (· + ·) (hχ.differential (splitStageInclusion d c h X)).symm hzero.symm))
  exact splitStage_exists_iso d c h f hf hB _ ν _ hχ.trivial hν.compact rfl hd Z

end ClassicalFPP.SectionFour
