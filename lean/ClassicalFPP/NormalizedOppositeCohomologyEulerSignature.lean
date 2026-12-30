import ClassicalFPP.HermitianCohomologyEulerSignature
import ClassicalFPP.CompactRelativeFreeCohomology
import ClassicalFPP.OppositeInducedCompactTensor

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "Y" => Q.normalizedOppositeCompactMultiplicityCoefficient hC hB Z T
local notation "C" => relativePairCochainComplex H MPair HPair hbr hadj hB hinc hder (Y) hFull

set_option maxHeartbeats 650000 in
/-- For the relative cochain complex computing a compact-type multiplicity,
the negative index in positive middle degree is the negative index of the
middle cochain form plus the signed Euler characteristic of the lower
cochain spaces. The form and perfect pairing are specified as hypotheses. -/
theorem normalizedOppositeCompactMultiplicity_negativeIndex_eq_euler
    [∀ i, FiniteDimensional ℂ ((C).X i)]
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (n : ℕ) (hn : n + 1 = Q.degree)
    (b : (C).X (n + 1) →ₗ⋆[ℂ] (C).X (n + 1) →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hsep : b.SeparatingLeft)
    (e : (C).X n →ₗ⋆[ℂ] (C).X (n + 2) →ₗ[ℂ] ℂ) (hperf : Function.Surjective e)
    (h : ∀ x z, b ((C).d n (n + 1) x) z = e x ((C).d (n + 1) (n + 2) z)) :
    let S := cochainShortComplexAtSuccessor (C) n
    let q := homologyHermitianForm S b hb e h
    (sigNeg (hermitianRealPart q).toQuadraticMap : ℤ) =
      sigNeg (hermitianRealPart b).toQuadraticMap +
        (-1 : ℤ) ^ (n + 1) *
          (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank ℝ ((C).X i)) := by
  have he (i : ℕ) (hi : i < n + 1) : (C).ExactAt i := by
    apply ((C).exactAt_iff_isZero_homology i).mpr
    exact Q.compactRelativeCohomology_isZero_of_free hC hB (Y)
      (Q.normalizedOppositeCompactMultiplicityCoefficient_free hC hB Z T)
      integral hIntegral h₁ i (hn ▸ hi)
  exact cohomologyHermitianForm_negativeIndex_eq_euler (C) n he b hb hsep e hperf h

end ClassicalFPP.ProperThetaStableParabolic
