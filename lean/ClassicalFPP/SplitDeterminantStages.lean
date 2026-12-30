import ClassicalFPP.SplitAssociatedSeries
import ClassicalFPP.SplitRelativeFlag

/-! Coarse twists and relative twists in split determinant coordinates. -/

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


/-- The parameter on a coarse Levi. Oddness converts the half trace
on the two signed blocks to a trace on the original axes. -/
theorem splitOuter_of_odd (c u : Fin n → ℝ)
    (ψ : ℝ → ℂ) (hψ : ∀ t, ψ (-t) = -ψ t) (hu : ∀ i, ψ (c i) = (u i : ℂ)) :
    SplitOuter c c u (lemma47SplitNormalizedData c) (zeroPrincipalStageParameter c ψ) := by
  refine ⟨fun _ _ ↦ Iff.rfl, rfl, rfl, ?_, rfl, ?_⟩
  · intro X Y h
    exact congrArg (fun z : par c ↦ (lemma47OriginalSplitLeviProjection n c z).val)
      (show (⟨X.val, X.property⟩ : par c) = Y from Subtype.ext h)
  · intro X
    refine (zeroPrincipalStageParameter_differential c ψ hψ X).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z ↦ z * ((E) X.val).val (.inl i) (.inl i)) (hu i)

variable (d c : Fin n → ℝ)
    (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))

/-- Restrict a determinant character to the relative parabolic inside
a common coarser Levi. -/
def splitDeterminantStage (h : ∀ i j, w c i < w c j → w d i < w d j)
    (Z : Representations.{0} (L d)) (ω : ℝ → ℂ) : SplitStage (fullLeviFibre d Z) c where
  data := splitStageNormalizedData d c f hf hB
  twist := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d ω)
  relative := by
    refine ⟨h, rfl, hf, ?_, rfl⟩
    intro Y X e
    exact congrArg (lemma47OriginalSplitLeviProjection n d)
      (show splitStageToFine d c Y = X from Subtype.ext e)

theorem splitDeterminantStage_zero (h : ∀ i j, w c i < w c j → w d i < w d j)
    (Z : Representations.{0} (L d)) :
    ∀ Y, (splitDeterminantStage d c f hf hB h Z (fun _ ↦ 0)).twist.differential Y = 0 := by
  intro Y
  change (zeroPrincipalStageParameter d (fun _ ↦ 0)).differential (splitStageToFine d c Y) = 0
  rw [zeroPrincipalStageParameter_differential d _ (by simp)]
  simp

end ClassicalFPP.SectionFour
