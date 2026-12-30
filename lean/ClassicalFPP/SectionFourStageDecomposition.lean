import ClassicalFPP.SectionFourInducedAdmissibility
import ClassicalFPP.UnitaryPairProjection

/-! Finite irreducible decompositions of the zero-parameter modules in
Proposition 4.5 under explicit finite generation and unitarity hypotheses. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "C" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)

section
variable (c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
    (S : Finset (Fin n))
local notation "U" => zeroPrincipalStageCoefficient c f hf (centralSubsetSignModule S)

/-- Finite generation and an invariant positive definite form suffice
for the decomposition of the actual relative sign induction. -/
theorem zeroPrincipalStage_decomposition_of_unitary
    (h : ∀ i j, w c i < w c j →
      w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j)
    (γ : PairConjugation (lemma47SplitLeviPair c))
    (hu : (U).IsUnitarizable γ)
    (hg : letI := (U).envelopingModule
      Module.Finite (UniversalEnvelopingAlgebra ℂ (lemma47OriginalSplitLeviLie n c)) (U).V) :
    (U).HasFiniteIrreducibleSum :=
  Representations.finite_irreducible_sum_of_admissible (X := U)
    (lemma47WallCompactAlgebraicPointsSeparate c) hu
    (zeroPrincipalStage_compactAdmissible c f hf S h) hg

end

section
variable (d c : Fin n → ℝ)
    (f : C c →ₐc[ℂ] C d)
    (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (C d))
    (Z : Representations.{0} (lemma47SplitLeviPair d))
local notation "M" => splitStageNormalizedData d c f hf hB
local notation "ξ" => splitStageInnerParameter d c f hf hB (zeroPrincipalStageParameter d (fun _ ↦ 0))
local notation "U" => (((M).parameterFunctor ξ (splitStage_levi_preservesBracket c)).obj Z)

/-- This includes the transported tensor of discrete planes and sign
characters. The finite multiplicities are needed only for the coefficient. -/
theorem mixedSplitStage_decomposition_of_unitary
    (hZ : Z.CompactAdmissible)
    (γ : PairConjugation (lemma47SplitLeviPair c))
    (hu : (U).IsUnitarizable γ)
    (hg : letI := (U).envelopingModule
      Module.Finite (UniversalEnvelopingAlgebra ℂ (lemma47OriginalSplitLeviLie n c)) (U).V) :
    (U).HasFiniteIrreducibleSum :=
  Representations.finite_irreducible_sum_of_admissible (X := U)
    (lemma47WallCompactAlgebraicPointsSeparate c) hu
    (mixedSplitStage_compactAdmissible d c f hf hB (fun _ ↦ 0) Z hZ) hg

end
end ClassicalFPP.SectionFour
