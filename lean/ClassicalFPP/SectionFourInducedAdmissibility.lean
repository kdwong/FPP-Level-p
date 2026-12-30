import AlgebraicFPP.RealLineCoefficients
import AlgebraicFPP.Symplectic.OrdinaryMultiplicity
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation


/-! Finite multiplicities for the two relative inductions in Proposition 4.5. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
variable {n : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "C" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)

/-- The finite sign coefficient is one-dimensional. -/
theorem zeroPrincipalStage_compactAdmissible (c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
    (S : Finset (Fin n))
    (h : ∀ i j, w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j) :
    (zeroPrincipalStageCoefficient c f hf (centralSubsetSignModule S)).CompactAdmissible := by
  let N := zeroPrincipalStageNormalizedData c f hf
  let χ := zeroPrincipalStageZeroCharacter c f hf
  let hP := zeroPrincipalStage_levi_preservesBracket c
  let Z : Representations.{0} (zeroSignCartanPair n) := centralSubsetSignModule S
  haveI : Module.Finite ℂ Z.V := inferInstanceAs (Module.Finite ℂ ℂ)
  exact N.compactAdmissible_induction hP χ rfl Z
    (Representations.compactAdmissible_of_finite_space Z)
    (zeroPrincipalStage_tangent_span c (zeroPrincipalStage_parabolic_le c h))

/-- The assertion includes arbitrary discrete-plane coefficients of finite
compact multiplicity. It applies at every continuous parameter. -/
theorem mixedSplitStage_compactAdmissible (d c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] C d)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (C d)) (φ : ℝ → ℂ)
    (Z : Representations.{0} (lemma47SplitLeviPair d)) (hZ : Z.CompactAdmissible) :
    let M := splitStageNormalizedData d c f hf hB
    let ξ := splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d φ)
    ((M.parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj Z).CompactAdmissible := by
  intro M ξ
  exact M.compactAdmissible_induction (splitStage_levi_preservesBracket c) ξ rfl Z hZ
    (lemma47Split_relative_compact_span d c)

end ClassicalFPP.SectionFour
