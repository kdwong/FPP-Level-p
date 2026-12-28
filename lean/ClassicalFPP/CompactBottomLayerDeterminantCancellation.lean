import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.RationalDeterminantTensor
import ClassicalFPP.RationalLineTwistTensor
import ClassicalFPP.CompactBottomLayerLeviMultiplicity
import ClassicalFPP.ParabolicCompactHermitian

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => Q.compactOppositeNilradical
local notation "V" => Q.noncompactRadicalSubspace
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB
local notation "cV" => Q.noncompactRadicalCoaction hC hB

local instance bottomCancellationNilradicalFinite : FiniteDimensional ℂ (N) :=
  Module.Finite.of_injective Q.compactOppositeNilradicalSpaceEquiv.toLinearMap
    Q.compactOppositeNilradicalSpaceEquiv.injective

local instance bottomCompactExteriorFinite : FiniteDimensional ℂ (⋀[ℂ]^Q.degree (N)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (N)).exteriorPower Q.degree)

local instance bottomNoncompactExteriorFinite : FiniteDimensional ℂ (DeterminantLine (V)) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (V)).exteriorPower (Module.finrank ℂ (V)))

/-- An underlying identification of the compact and noncompact determinant lines.
The normalized coefficient supplies the missing determinant character. -/
def compactBottomLayerDeterminantLineEquiv :
    (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] DeterminantLine (V) :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    rw [exteriorPower.finrank_eq, Q.finrank_compactOppositeNilradical hC hB,
      Nat.choose_self, determinantLine_finrank]))

private theorem compact_determinant_atPoint (p : B →ₐ[ℂ] ℂ) (ξ : ⋀[ℂ]^Q.degree (N)) :
    atPoint p (exteriorPowerComodule (cN) Q.degree) ξ = (atPoint p (cN)).det • ξ :=
  topExterior_atPoint_of_finrank_eq (W := N) (cN) Q.degree
    (Q.finrank_compactOppositeNilradical hC hB) p ξ

variable (Z : Representations.{u} Q.leviPair)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z

private abbrev normalizedCoefficientCoaction : TauCeti.Comodule ℂ B Z.V := (VZ).coaction

local instance bottomNormalizedDeterminantTensorAddCommGroup :
    AddCommGroup (Q.CompactOppositeDeterminantLeviSpace hC hB Z) := TensorProduct.addCommGroup

local instance bottomNoncompactDeterminantTensorAddCommGroup :
    AddCommGroup (DeterminantLine (V) ⊗[ℂ] Z.V) := TensorProduct.addCommGroup

/-- The actual determinant tensor normalized coefficient identifies linearly
with the noncompact determinant tensor original inducing coefficient. -/
def compactBottomLayerNormalizedCoefficientEquiv :
    Q.CompactOppositeDeterminantLeviSpace hC hB Z ≃ₗ[ℂ] (DeterminantLine (V) ⊗[ℂ] Z.V) :=
  (Q.compactBottomLayerDeterminantLineEquiv hC hB).rTensor Z.V

/-- The rational noncompact determinant twist of the original inducing coefficient. -/
abbrev noncompactDeterminantCoefficientCoaction :
    TauCeti.Comodule ℂ B (DeterminantLine (V) ⊗[ℂ] Z.V) :=
  letI := determinantLineCoaction (cV)
  letI := Z.coaction
  tensor ℂ B (DeterminantLine (V)) Z.V

private theorem normalized_coefficient_atPoint (p : B →ₐ[ℂ] ℂ) (z : Z.V) :
    atPoint p (VZ).coaction z = p Q.determinantCharacter • atPoint p Z.coaction z :=
  (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ atPoint p c z)
    ((Representations.inflate_coaction
      (compactIntersectionIncl (P := P) Q.oppositeParabolic)
      (Q.compactOppositeParabolicPair_intoOpposite_inclusion hC hB)
      (Q.compactOppositeParabolicPair_intoOpposite_adjoint hC hB)
      (Q.inflateOpposite (Q.normalizedLevi Z))).trans
      (Representations.inflate_coaction Q.oppositeLeviProjection Q.opposite_projection_inclusion
        Q.oppositeLeviProjection_rational (Q.normalizedLevi Z)))).trans
    (Q.normalizedLevi_atPoint_action Z p z)

set_option backward.isDefEq.respectTransparency false in
/-- Determinant cancellation for precisely the normalized rational coefficient in
the actual bottom-layer multiplicity formula, including induction degree zero. -/
theorem compactBottomLayerNormalizedCoefficientEquiv_colinear :
    (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z).toLinearMap.rTensor B ∘ₗ
        (Q.compactOppositeDeterminantLeviCoaction hC hB Z).coact =
      (Q.noncompactDeterminantCoefficientCoaction hC hB Z).coact ∘ₗ
        (Q.compactBottomLayerNormalizedCoefficientEquiv hC hB Z).toLinearMap := by
  have hd (p : B →ₐ[ℂ] ℂ) :
      (atPoint p (cN)).det * p Q.determinantCharacter = (atPoint p (cV)).det := by
    have he := Q.radical_det_mul_compactOpposite_det hC hB p
    rw [det_atPoint] at he
    exact (mul_comm _ _).trans he
  exact lineTwistTensorEquiv_colinear hB
    (exteriorPowerComodule (cN) Q.degree) (determinantLineCoaction (cV))
    (Q.normalizedCoefficientCoaction hC hB Z) Z.coaction
    (Q.compactBottomLayerDeterminantLineEquiv hC hB)
    (fun p ↦ (atPoint p (cN)).det) (fun p ↦ p Q.determinantCharacter)
    (fun p ↦ (atPoint p (cV)).det)
    (Q.compact_determinant_atPoint hC hB) (determinantLine_atPoint (cV))
    (Q.normalized_coefficient_atPoint hC hB Z) hd

end ClassicalFPP.ProperThetaStableParabolic
