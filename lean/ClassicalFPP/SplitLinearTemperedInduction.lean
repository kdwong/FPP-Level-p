import ClassicalFPP.SplitTemperedInduction
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourZeroPrincipalStages

/-! The zero parameter in induction between two split Levis. -/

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
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n


set_option allowUnsafeReducibility true in
attribute [local irreducible] NormalizedData.parameterFunctor

/-- Local finite decomposition for a discrete tensor induced at zero
between the two specified flags. -/
theorem linearDiscreteStage_decomposition
    (d c : Fin n → ℝ)
    (href : ∀ i j, w c i < w c j → w d i < w d j)
    (f : B c →ₐc[ℂ] B d)
    (hf : f.comp (r c) = r d) (hB : AlgebraicPointsSeparate (B d))
    (Z : Representations.{0} (L d)) (hZ : LinearDiscreteSeriesPresentation d Z) :
    let M := splitStageNormalizedData d c f hf hB
    let ξ := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d (fun _ ↦ 0))
    ((M.parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj Z).LocallyFiniteSum := by
  let M := splitStageNormalizedData d c f hf hB
  let ξ := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d (fun _ ↦ 0))
  have hd : RelativeSplitInduction d c M ξ Z := by
    refine ⟨href, rfl, ⟨LieHom.id, ?_, ?_⟩, rfl, ?_⟩
    · change DiscreteSplitFibre d (L d) (f.comp (r c)) LieHom.id Z
      rw [hf]
      exact .linear Z hZ
    · intro Y X h
      exact congrArg (lemma47OriginalSplitLeviProjection n d) (show splitStageToFine d c Y = X from Subtype.ext h)
    · intro Y
      change (zeroPrincipalStageParameter d (fun _ ↦ 0)).differential (splitStageToFine d c Y) = 0
      rw [zeroPrincipalStageParameter_differential d _ (by simp)]
      simp
  exact RelativeSplitInduction.decomposition (splitStage_levi_preservesBracket c) hd

end ClassicalFPP.SectionFour
